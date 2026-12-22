import KSRefinement.StripSummation
import KSRefinement.TreeCoordinates

/-!
# Relabeling the aliases

Period shifts and reflection with complex conjugation are both obtained
from one covariance calculation. At a period shift the permutation is
subtraction in the finite momentum group, including at N = 1.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric
open scoped ComplexConjugate
open Fin.CommRing

structure Relabel (N : ℕ) (u z : Point) where
  σ : Equiv.Perm (Alias N)
  φ : ℂ ≃ₐ[ℝ] ℂ
  waves : ∀ (rev : Bool) m i, wave rev z (σ m) i = φ (wave rev u m i)

def period (k : Cover.Site) : Point := fun i => 2 * (π:ℂ) * (k i)

namespace Relabel

variable {N : ℕ} {u z : Point}

private theorem periodic_exp (hN : 0 < N) (rev : Bool) {a b : ℂ} {l : ℤ}
    (h : a = b + 2*(π:ℂ)*N*l) :
    Complex.exp (a / N * direction rev) = Complex.exp (b / N * direction rev) := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  cases rev
  · refine ⟨l,?_⟩
    rw [h,direction]; simp only [Bool.false_eq_true,↓reduceIte]
    field_simp
  · refine ⟨-l,?_⟩
    simp only [h,direction,↓reduceIte,Int.cast_neg]
    field_simp
    ring

def translate (hN : 0 < N) (u : Point) (k : Cover.Site) : Relabel N u (u + period k) := by
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨Equiv.subRight (fun i => (k i:Fin N)), AlgEquiv.refl, ?_⟩
  intro rev m i
  let n := m - (fun j => (k j:Fin N))
  have hd : (N:ℤ) ∣ k i + (n i).val - (m i).val := by
    rw [← CharP.intCast_eq_zero_iff (Fin N)]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self,n,Pi.sub_apply]
    abel
  obtain ⟨l,hl⟩ := hd
  have he : (k i:ℂ) + (n i).val - (m i).val = (N:ℂ)*l := by exact_mod_cast hl
  change wave rev (u + period k) n i = wave rev u m i
  apply periodic_exp hN rev (l := l)
  simp only [momentum,period,Pi.add_apply]
  linear_combination (2*(π:ℂ)) * he

def reflect (hN : 0 < N) (θ : Momentum) : Relabel N (center θ) (center (-θ)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨Equiv.neg _,Complex.conjAe,?_⟩
  intro rev m i
  have hd : (N:ℤ) ∣ ((-m) i).val + ((m i).val:ℤ) := by
    rw [← CharP.intCast_eq_zero_iff (Fin N)]
    simp only [Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self,Pi.neg_apply,neg_add_cancel]
  obtain ⟨l,hl⟩ := hd
  have he : (((-m) i).val:ℂ) + (m i).val = (N:ℂ)*l := by exact_mod_cast hl
  have hw : momentum (center (-θ)) (-m) i =
      -momentum (center θ) m i + 2*(π:ℂ)*N*l := by
    simp only [momentum,center,Pi.neg_apply,Complex.ofReal_neg] at *
    linear_combination (2*(π:ℂ)) * he
  change wave rev (center (-θ)) (-m) i = conj (wave rev (center θ) m i)
  rw [wave,periodic_exp hN rev hw,wave,← Complex.exp_conj]
  cases rev <;> simp [momentum_real,direction,neg_div]

variable (S : Relabel N u z)

theorem real (x : ℝ) : S.φ (x:ℂ) = x := S.φ.commutes x

theorem difference (rev : Bool) (m : Alias N) (i : Dir) :
    diff rev z (S.σ m) i = S.φ (diff rev u m i) := by
  simp only [diff,S.waves,map_mul,map_sub,map_one,map_natCast]

theorem boxes (rev : Bool) (m : Alias N) (i : Dir) :
    box rev z (S.σ m) i = S.φ (box rev u m i) := by
  simp only [box,S.waves,map_div₀,map_sum,map_pow,map_natCast]

theorem vertices (m : Alias N) : vertex z (S.σ m) = S.φ (vertex u m) := by
  simp only [vertex,S.boxes,map_prod,map_mul]

theorem links (rev : Bool) (m : Alias N) (i : Dir) :
    link rev z (S.σ m) i = S.φ (link rev u m i) := by
  simp only [link,S.vertices,S.boxes,map_mul]

theorem gram_eq : gram N z = S.φ (gram N u) := by
  rw [gram,← Equiv.sum_comp S.σ]
  simp only [gram,S.vertices,map_sum,map_pow]

theorem series_eq (n : ℕ) (x : ℂ) : series n (S.φ x) = S.φ (series n x) := by
  let e := S.φ.toLinearEquiv.toContinuousLinearEquiv
  rw [series,series,show S.φ (∑' j, coeff n x j) = ∑' j, S.φ (coeff n x j) from e.map_tsum]
  exact tsum_congr fun j => by simp [coeff]

theorem oscill_eq (c : ℝ) (n : ℕ) (m : Alias N) :
    oscill c n z (S.σ m) = S.φ (oscill c n u m) := by
  simp only [oscill,← S.series_eq,spatial,S.waves,map_mul,map_add,map_pow,map_sub,map_one,S.real]

theorem weights (c : ℝ) (m : Alias N) (i j : Dir) :
    weight c z (S.σ m,i,j) = S.φ (weight c u (m,i,j)) := by
  unfold weight
  split <;> simp [magnetic,temporal,S.waves,S.oscill_eq,S.real,map_ofNat]

end Relabel
end KS.Strip
