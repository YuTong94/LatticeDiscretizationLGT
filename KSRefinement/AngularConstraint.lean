import KSRefinement.AngularLift

/-!
# Restoring the endpoint convention of the grouped differential

The straight block constraint and the differential of the raw rule
differ by an exact cochain. Copying the discrepancy to the cell walls
restores the raw constraint and does not alter a single plaquette.
-/

noncomputable section
namespace KS.Flat
open Cover Stencil Cube

theorem straight_group (k : ℕ) (A : Cochain) (e : Edge) :
    straight^[k] A e = ((2^k:ℕ):ℝ) * Block.block (2^k) A e := by
  induction k generalizing e with
  | zero => simp [Binary.identity_block]
  | succ k ih =>
    rw [Function.iterate_succ_apply',show straight (straight^[k] A) e = _ from
      Binary.scalar_sum (straight^[k] A) e,pow_succ' (2:ℕ),Binary.nested]
    have he : straight^[k] A = fun d => Block.block (2^k) A d * ((2^k:ℕ):ℝ) :=
      funext fun d => (ih d).trans (mul_comm ..)
    rw [he,Block.block_mul,Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem straight_raw (k : ℕ) (B : Cochain) :
    ∃ g, straight^[k] B - raw^[k] B = grad g := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    funext e
    simp [grad]
  | succ k ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨mean (straight^[k] B) + (fun x => g (2 • x)),?_⟩
    have h := congrArg raw hg
    rw [raw_rows.minus,raw_grad] at h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' raw]
    have hh : grad (mean (straight^[k] B) + fun x => g (2 • x)) =
        grad (mean (straight^[k] B)) + grad (fun x => g (2 • x)) := by
      funext e
      simp only [grad,Pi.add_apply]
      abel
    rw [hh,← h]
    unfold raw
    abel

def restore (k : ℕ) (A B : Cochain) :=
  fix (2^k) (B + copy (2^k) (A - raw^[k] B))

theorem raw_restore (k : ℕ) {A B : Cochain} (h : straight^[k] B = A) :
    raw^[k] (restore k A B) = A := by
  obtain ⟨g,hg⟩ := straight_raw k B
  rw [h] at hg
  have he : ∀ D E, raw^[k] (D + E) = raw^[k] D + raw^[k] E :=
    fun D E => map_add (raw_rows.iterate k).linear D E
  rw [restore,raw_fix,hg,copy_grad (by positivity),he,raw_group_grad]
  simp only [anchor_cell (by positivity : 0 < (2:ℕ)^k),← hg,add_sub_cancel]

theorem curl_restore (k : ℕ) {A B : Cochain} (h : straight^[k] B = A) :
    curl (restore k A B) = curl B := by
  obtain ⟨g,hg⟩ := straight_raw k B
  rw [h] at hg
  have he : ∀ D E, curl (D + E) = curl D + curl E :=
    fun D E => map_add curl_rows.linear D E
  rw [restore,hg,copy_grad (by positivity),fix,curl_rows.minus,he]
  funext f
  simp only [Pi.sub_apply,Pi.add_apply,curl_grad,add_zero,sub_zero]

theorem Periodic.restore {N T k : ℕ} {A B : Cochain}
    (ha : Periodic N T A) (hb : Periodic (N*2^k) (T*2^k) B) :
    Periodic (N*2^k) (T*2^k) (Flat.restore k A B) := by
  apply of_anchor_move (by positivity)
  intro z hz
  have hs : 0 < (2:ℕ)^k := by positivity
  have hw := hb.move_eq (Grid.project_smul hz (2^k))
  have hr : move z (A - Flat.raw^[k] B) = A - Flat.raw^[k] B := by
    change move z A - move z (Flat.raw^[k] B) = _
    rw [ha.move_eq hz,hb.raw.move_eq hz]
  rw [Flat.restore,← fix_shift hs]
  apply congrArg (fix (2^k))
  exact congrArg₂ (· + ·) hw ((copy_shift hs z _).symm.trans (congrArg (copy _) hr))

end KS.Flat
