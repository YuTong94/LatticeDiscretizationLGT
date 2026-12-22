import KSRefinement.ConstraintMixed

/-!
# Uniform bounds on all the cover variations

Compactness is used only for an output at a single origin. Arbitrary
mixed directions on the cover are allowed, so repeated coordinates
on a short period need no separate treatment.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Cube Smooth Filter Topology Finset
open scoped Classical

variable {n k : ℕ} {r : ℝ}

def mixedBox (n : ℕ) (r : ℝ) : Set (MixedData n) :=
  {B : Links | Axial.Regular r B} ×ˢ {X | InBox r X} ×ˢ {Y | ∀ i, InBox 1 (Y i)}

theorem regular_compact (r : ℝ) : IsCompact {B : Links | Axial.Regular r B} := by
  suffices IsClosed {B : Links | Axial.Regular r B} from this.isCompact
  simp only [Axial.Regular,Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (face_gap_continuous x i j) continuous_const

theorem mixed_compact (n : ℕ) (r : ℝ) : IsCompact (mixedBox n r) :=
  (regular_compact r).prod ((box_compact r).prod
    (isCompact_pi_infinite (ι := Fin n) (X := fun _ => Coordinates)
      (s := fun _ => {Y | InBox 1 Y}) fun _ => box_compact 1))

theorem mixed_bound (k n : ℕ) (hr : 0 < r) (hs : 48*(640^k*(12*r+r)) < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ B X (Y : Fin n → Coordinates), Axial.Regular r B →
      InBox r X → (∀ j, InBox 1 (Y j)) → ∀ e i, ‖mixed k (B,X,Y) e i‖ ≤ M := by
  let H (p : MixedData n) (a : Fin 3 × Fin 3) := mixed k p (0,a.1) a.2
  have hc : ContinuousOn H (mixedBox n r) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro a
    exact mixed_continuous (p := p) (r := r) k hp.1 hp.2.1 hr.le hs (0,a.1) a.2
  obtain ⟨A,ha⟩ := (mixed_compact n r).exists_bound_of_continuousOn hc
  refine ⟨|A|+1,by positivity,?_⟩
  rintro B X Y hb hx hy ⟨v,j⟩ i
  let q := moveMixed k v (B,X,Y)
  have hq : q ∈ mixedBox n r :=
    ⟨translate_regular hb v,hx.move _,fun j => (hy j).move _⟩
  have he : ‖mixed k q (0,j) i‖ ≤ |A|+1 :=
    (norm_le_pi_norm (H q) (j,i)).trans ((ha q hq).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  simpa only [q,mixed_move,shift_apply,add_zero] using he

theorem mixed_radius (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ 48*(640^k*(12*r+r)) < 1 := by
  let r := 1/(2*48*(640:ℝ)^k*13)
  have he : 48 * (640^k * (12*r+r)) = (1:ℝ)/2 := by
    unfold r
    field_simp
    ring
  exact ⟨r,by unfold r; positivity,he.trans_lt (by norm_num)⟩

end KS.Flat
