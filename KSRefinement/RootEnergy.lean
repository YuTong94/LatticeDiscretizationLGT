import KSRefinement.EnergyDensity
import KSRefinement.CutoffRate

/-!
# Assigning the integrated energy to half-open coarse cubes

The normalization is the volume 1/N³. All inputs are in physical units
at the coarse spacing. In particular there is a single cube per root,
regardless of the number of microscopic steps in the hierarchy.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge size cell anchor)
open Fiber (Alias Dir)
open Finset Real

variable {c p : ℝ} {N M s : ℕ}

def cube (N : ℕ) (f : Alias N → ℝ) := (∑ u, f u) / (N:ℝ)^3

def site (z : Site) (u : Alias N) := N • z + anchor u

def rooted (N : ℕ) (c : ℝ) (z : Site) (a b : Edge) :=
  cube N fun u => density N c (site z u) a b

theorem cube_const (hN : 0 < N) (b : ℝ) : cube N (fun _ => b) = b := by
  rw [cube,sum_const,card_univ,Cover.child_card,nsmul_eq_mul,Nat.cast_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne'))]

theorem cube_sub (f g : Alias N → ℝ) :
    cube N f - cube N g = cube N (fun u => f u - g u) := by
  rw [cube,cube,cube,sum_sub_distrib,sub_div]

theorem cube_le (hN : 0 < N) {f : Alias N → ℝ} {D : ℝ} (hf : ∀ u, |f u| ≤ D) :
    |cube N f| ≤ D := by
  refine le_trans ?_ (cube_const hN D).le
  rw [cube,cube,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)^3)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun u _ => hf u)) (by positivity)

theorem cube_split (f : Alias (M*N) → ℝ) :
    cube (M*N) f = cube M (fun u => cube N (fun v => f (Grouping.join v u))) := by
  unfold cube
  rw [Grouping.sum_join,sum_comm,← sum_div,div_div,Nat.cast_mul]
  ring

theorem cell_site (hN : 0 < N) (z : Site) (u : Alias N) : cell N (site z u) = z := by
  funext i
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hu : ((u i).val:ℤ) < N := by exact_mod_cast (u i).isLt
  simp only [cell,site,Pi.add_apply,Pi.smul_apply,anchor]
  rw [nsmul_eq_mul,add_comm,Int.add_mul_ediv_left _ _ hn,Int.ediv_eq_zero_of_lt (by omega) hu,
    zero_add]

theorem site_join (z : Site) (u : Alias M) (v : Alias N) :
    site z (Grouping.join v u) = N • site z u + anchor v := by
  rw [site,site,Block.anchor_join,smul_add,← mul_smul,Nat.mul_comm M N,add_assoc]

theorem size_two (v : Alias 2) : size (anchor v) ≤ 3 := by
  apply Finset.sup_le_iff.mpr
  intro j _
  rw [anchor,Int.natAbs_natCast]
  exact (v j).isLt.le.trans (by decide)

theorem rooted_bound (hc : Short c) (hN : 0 < N) (z : Site) (a b : Edge) :
    |rooted N c z a b| ≤ densityCost c *
      exp (-exponent c * (size (a.1-z) + (size (b.1-z):ℝ))) := by
  apply cube_le hN
  intro u
  simpa only [weight,cell_site hN,mul_add,exp_add,mul_assoc]
    using density_bound hc hN (site z u) a b

theorem rooted_comm (N : ℕ) (c : ℝ) (z : Site) (a b : Edge) :
    rooted N c z a b = rooted N c z b a := by
  unfold rooted
  exact congrArg (cube N) (funext fun _ => density_comm _ _ _ _ _)

theorem rooted_nonneg (hc : 0 < c) (N : ℕ) (z : Site) (a : Edge) : 0 ≤ rooted N c z a a :=
  div_nonneg (sum_nonneg fun _ _ => density_nonneg hc _ _ _) (by positivity)

theorem rooted_step (hc : Short c) (hN : 0 < N) (z : Site) (a b : Edge) :
    |rooted N c z a b - rooted (2*N) c z a b| ≤ densityChange c / Dyadic.quarter N := by
  rw [Nat.mul_comm 2 N,rooted,rooted,cube_split,cube_sub]
  apply cube_le hN
  intro u
  rw [← cube_const (by decide : 0 < 2) (density _ _ _ _ _),cube_sub]
  apply cube_le (by decide)
  intro v
  rw [site_join,Nat.mul_comm N 2]
  exact density_error hc hN _ (size_two v) _ _

def compareCost (c p : ℝ) := Dyadic.mixed (2 * densityCost c) (16 * densityChange c) p

theorem compareCost_nonneg (hc : 0 < c) (p : ℝ) : 0 ≤ compareCost c p :=
  Dyadic.mixed_nonneg (mul_nonneg zero_le_two (densityCost_pos hc).le)
    (mul_nonneg (by norm_num) (densityChange_pos hc).le) _

theorem rooted_comparison (hc : Short c) (hs : 0 < s) (hp : 0 < p) (hu : p < 1/4)
    (m k l : ℕ) (z : Site) (a b : Edge) :
    |rooted (2^k*s^m) c z a b - rooted (2^l*s^m) c z a b| ≤
      compareCost c p * ((s:ℝ)^(-p))^m *
        exp (-(exponent c * (1-4*p)) * (size (a.1-z) + (size (b.1-z):ℝ))) := by
  have ht := Dyadic.quarter_between (f := fun M => rooted M c z a b)
    (densityChange_pos hc.1).le (fun M hM => by rw [Real.dist_eq]; exact rooted_step hc hM _ _ _)
    (pow_pos hs m) k l
  rw [Real.dist_eq] at ht
  rw [show -(exponent c * (1-4*p)) * (size (a.1-z) + (size (b.1-z):ℝ)) =
    -exponent c * (size (a.1-z) + (size (b.1-z):ℝ)) * (1-4*p) by ring]
  apply Dyadic.cutoff_rate hs m hp hu _ (mul_nonneg zero_le_two (densityCost_pos hc.1).le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (densityChange_pos hc.1).le)
    (abs_nonneg _) _ ht
  exact ((abs_sub _ _).trans (add_le_add (rooted_bound hc (by positivity) z a b)
    (rooted_bound hc (by positivity) z a b))).trans_eq (by ring)

end KS.SlabTime
