import KSRefinement.LocalOrder

/-!
# The common germ of the selected hard solution

The rectified equation has the same right hand side for all
interactions. Compare solutions inside the smaller chart by
injectivity. The weighted logarithms of the planted field are
first order in the joint variables at the trivial field.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Rooted Iteration
open Cover (Component Site)
variable {W : Schedule} {B : Interaction W} (P : ShellChart B k) {i : ℕ}

open Decay

def plantedField (i : ℕ) (p : CubeData i k) :=
  planted k (readB (cubeInput i p.1)) Q.d p.2

theorem field_background (i : ℕ) (p : CubeData i k) :
    Q.plantedField i p = background (i+1) (i+1) k (cubeLinks i p.1) (Q.cubeSolve i p) := by
  simp only [plantedField,planted,cubeSolve,solution,readB,coarseField,
    (Torus.chart _ _).pack_read,cubeLinks]

theorem solve_germ (i : ℕ) : Q.cubeSolve i =ᶠ[𝓝 0] P.cubeSolve i := by
  have hr := Q.R.valid.size.box.pos.trans_le Q.R.valid.size.outer
  obtain ⟨a,ha,_,h₁⟩ := Q.solve_chart hr
  obtain ⟨b,hb,_,h₂⟩ := P.solve_chart hr
  filter_upwards [near_zero (E := CubeData i k) ha,near_zero hb] with p hp hp'
  obtain ⟨hh,hq,hq',_⟩ := h₁ i p hp
  obtain ⟨_,_,hy,hy'⟩ := h₂ i p hp'
  exact hh.injective hq.le ((norm_snd_le _).trans hy'.le)
    ((sub_eq_zero.mp hq').trans (sub_eq_zero.mp hy).symm)

theorem field_germ (i : ℕ) : Q.plantedField i =ᶠ[𝓝 0] P.plantedField i := by
  filter_upwards [Q.solve_germ P i] with p hp
  rw [Q.field_background,P.field_background,hp]

theorem solve_origin (i : ℕ) : Q.cubeSolve i 0 = 0 := by
  by_contra hh
  obtain ⟨s,hs,h⟩ := Q.solve_small (norm_pos_iff.mpr hh)
  exact lt_irrefl _ (h i 0 (by simpa only [norm_zero] using hs))

theorem center_origin (m i : ℕ) : Q.cubeCenter m i 0 = 0 := by
  by_contra hh
  obtain ⟨s,hs,_,h⟩ := Q.small_center_graph (norm_pos_iff.mpr hh)
  exact lt_irrefl _ ((norm_snd_le _).trans_lt (h m i 0 (by simpa only [norm_zero] using hs)))

theorem absolute_origin (i k : ℕ) : absolute i k 0 = 0 := by
  by_contra hh
  obtain ⟨s,hs⟩ := joint_radius k (norm_pos_iff.mpr hh)
  exact lt_irrefl _ (lt_min_iff.mp (hs.size (p := (0 : CubeData i k))
    (by simpa only [norm_zero] using hs.pos.le))).1

def centerPair (m i : ℕ) (x : LogField) : CubeData i k := (x,Q.cubeCenter m i x)

theorem center_order (hA : A.Regular) (m i : ℕ) : Vanishes 1 (Q.centerPair m i) := by
  obtain ⟨s,hs,u,_,hb⟩ := Q.center_derivatives hA 1
  exact Vanishes.identity.prod (Vanishes.of_bound hs (hb m i) (Q.center_origin m i))

theorem absolute_order (i : ℕ) :
    Vanishes 1 (fun p : CubeData i k => absolute i k (p.1,Q.cubeSolve i p)) := by
  obtain ⟨s,hs,w,_,h⟩ := Q.solve_bound 1
  obtain ⟨C,_,hb⟩ := absolute_bound 1
  have hf := Vanishes.of_bound zero_lt_one
    (fun x hx => hb i k x hx.le) (absolute_origin i k)
  have hx : Vanishes 1 (fun p : CubeData i k => p.1) :=
    ⟨1,zero_le_one,Eventually.of_forall fun p => by simpa only [pow_one,one_mul] using norm_fst_le p⟩
  exact hf.comp (hx.prod (Vanishes.of_bound hs (h i) (Q.solve_origin i)))

theorem weighted_order (i : ℕ) (z : Site) :
    Vanishes 1 (fun p => weightedColors z (Q.plantedField i p)) := by
  have hh : Vanishes 1 (fun x : CubeSlice i k => weightedColors z (nonlinear x)) := by
    obtain ⟨C,hc,h⟩ := (weightedColors_derivative (N := i+1) (T := i+1) (k := k)
      z).isBigO_sub.exists_nonneg
    exact ⟨C,hc,by simpa only [weightedColors_zero,sub_zero,pow_one] using h.bound⟩
  apply (hh.comp (Q.absolute_order i)).congr
  obtain ⟨s,hs⟩ := joint_radius k zero_lt_one
  obtain ⟨a,ha,h⟩ := Q.solve_small hs.pos
  filter_upwards [near_zero (E := CubeData i k) ha,near_zero hs.pos] with p hp hp'
  have he : ‖(p.1,Q.cubeSolve i p)‖ ≤ s :=
    norm_prod_le_iff.mpr ⟨(norm_fst_le p).trans hp'.le,(h i p hp).le⟩
  rw [Q.field_background,nonlinear,hs.realize_eq he]

theorem density_order (i : ℕ) (z : Site) {μ : ℝ} (hμ : 0 < μ) (a : Coeff Component n) :
    Vanishes n (fun p => density μ a z (Q.plantedField i p)) := by
  obtain ⟨C,hc,h⟩ := Q.weighted_order i z
  let L := form hμ 2 Cover.radius n a
  refine ⟨‖L‖*C^n,by positivity,?_⟩
  filter_upwards [h] with p hp
  rw [density_weighted hμ]
  rw [pow_one] at hp
  have he := L.le_opNorm_mul_prod_of_le
    (m := fun _ => weightedColors z (Q.plantedField i p)) (fun _ => hp)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,mul_assoc] using he

end KS.Tile.ShellChart
