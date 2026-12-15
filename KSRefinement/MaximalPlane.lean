import KSRefinement.MaximalCycle

/-!
# Spatial maximum in two dimensions

Apply the periodic row inequality twice. Four point estimates
suffice, one for each combination of zero or one difference per axis.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]

def localRow (k : ℕ) (r : ℝ) (f : Field N) (y : ZMod N) :=
  row k r (fun i => |f (i,y)|^k) (fun i => |r * diff (axis 0) f (i,y)|^k)

theorem localRow_le (hk : 0 < k) (hr : 0 < r) (f : Field N) (i y : ZMod N) :
    |f (i,y)|^k ≤ localRow k r f y := by
  refine row_le hk hr (fun j => f (j,y)) (fun _ => le_rfl) ?_ i
  intro j
  simp [diff_apply,axis]

theorem localRow_bound {F : Ω → Field N} (hr : 0 < r) (hr' : r ≤ 2)
    (hF : ∀ z, MeanBound μ (fun x => |F x z|^k) b)
    (hG : ∀ z, MeanBound μ (fun x => |r * diff (axis 0) (F x) z|^k) b) (y : ZMod N) :
    MeanBound μ (fun x => localRow k r (F x) y) (rowCost k / r * b) :=
  row_bound k hr hr' (fun j => hF (j,y)) (fun j => hG (j,y))

theorem pi_attain [Fintype I] [Nonempty I] (f : I → ℝ) : ∃ i, ‖f‖ = |f i| := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun z => |f z|) univ_nonempty
  exact ⟨i,le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    (fun j => hi j (mem_univ _))) (norm_le_pi_norm f i)⟩

theorem plane_le (hk : 0 < k) (hr : 0 < r) (f : Field N) :
    ‖f‖^k ≤ row k r (localRow k r f) (localRow k r (r • diff (axis 1) f)) := by
  obtain ⟨⟨i,j⟩,hi⟩ := pi_attain f
  rw [hi]
  refine row_le hk hr (fun y => f (i,y)) (localRow_le hk hr f i) ?_ j
  intro y
  simpa [diff_apply,axis] using localRow_le hk hr (r • diff (axis 1) f) i y

theorem plane_bound {F : Ω → Field N} (hk : 0 < k) (hr : 0 < r) (hr' : r ≤ 2)
    (hm : Measurable F)
    (hF : ∀ z, MeanBound μ (fun x => |F x z|^k) b)
    (hD : ∀ i : Fin 2, ∀ z, MeanBound μ (fun x => |r * diff (axis i) (F x) z|^k) b)
    (hE : ∀ z, MeanBound μ
      (fun x => |r^2 * diff (axis 0) (diff (axis 1) (F x)) z|^k) b) :
    MeanBound μ (fun x => ‖F x‖^k) ((rowCost k/r)^2 * b) := by
  let G : Ω → Field N := fun x => r • diff (axis 1) (F x)
  have hG (z) : MeanBound μ (fun x => |G x z|^k) b := hD 1 z
  have hG' (z) : MeanBound μ (fun x => |r * diff (axis 0) (G x) z|^k) b := by
    simp only [G,map_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,← sq]
    exact hE z
  have h := row_bound k hr hr' (localRow_bound hr hr' hF (hD 0))
    (localRow_bound hr hr' hG hG')
  rw [sq,mul_assoc]
  exact h.major (hm.norm.pow_const _) (fun _ => by positivity) (fun x => plane_le hk hr (F x))

end KS.Maximal
