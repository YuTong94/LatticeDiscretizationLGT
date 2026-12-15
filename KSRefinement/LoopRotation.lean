import KSRefinement.ContractionBatch

/-!
# The rooted fluctuation source is invariant under site rotations

A local identity between the potentials suffices, even if the two
cutoffs used in their global extensions are unrelated. The conclusion
holds separately at each anchor and each order.
-/
noncomputable section
namespace KS.Shell
open Decay Finset Filter Topology
open scoped Classical Matrix
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {L n k : ℕ} {C D : ℝ} {v v' : ℕ → Row J → ℝ} {F G : Row J → ℝ}

open RegularTest
variable {C' D' : ℝ} {p : J → ℝ} {R : Rotation J}

namespace PairWord

theorem rotate_batch (ha : Perturbation v L k C D) (hb : Perturbation v' L k C' D')
    (hf : RegularTest (k+1) F) (hg : RegularTest (k+1) G)
    (h : F =ᶠ[𝓝 0] G ∘ R.op) (hv : ∀ j ∈ range L, v j =ᶠ[𝓝 0] v' j ∘ R.op)
    (hp : R.Preserves p) (hr : 2*(n+1) ≤ k+1) (W : ℕ → ℕ → ℝ) :
    batch v F L n p W =ᶠ[𝓝 0] batch v' G L n p W ∘ R.op := by
  induction n generalizing W with
  | zero =>
    have he := rotate_act R (hg.lower (by omega : 2 ≤ k+1)) h hb.diff hv hp
    filter_upwards [eventually_all.mpr he] with x hx
    rw [Function.comp_apply,batch_first,batch_first]
    exact sum_congr rfl fun o _ => congrArg (bump W o 0 0 * ·) (hx o)
  | succ n ih =>
    have h' : 2*(n+1)+2 ≤ k+1 := by omega
    have hp' : R.Preserves (fun _ => 1) := fun _ _ ne => (ne rfl).elim
    have he (o : Option (Fin L)) := rotate_act R
      (batch_regular hb (hg.lower h') h' p (bump W o))
      (ih (by omega) (bump W o)) hb.diff hv hp' o
    filter_upwards [eventually_all.mpr he] with x hx
    rw [Function.comp_apply,batch_succ ha (hf.lower h') h',batch_succ hb (hg.lower h') h']
    exact sum_congr rfl fun o _ => hx o

theorem batch_origin {X : Type} [DecidableEq X] (anchor : J → X) (v : ℕ → Row J → ℝ)
    (m n d : ℕ) (x : X) :
    (∑ w : PairWord J 5 (n+1),
      if anchor (w 0).1 = x then contribution v (v m) m w d else 0) =
    batch v (v m) 5 n (fun i => if anchor i = x then 1 else 0)
      (fun b q => if d = m+b then factor q else 0) 0 := by
  unfold batch mix contribution
  refine sum_congr rfl fun w _ => ?_
  by_cases he : anchor (w 0).1 = x <;> by_cases hd : d = m + degree w <;> simp [he,hd]

end PairWord

theorem loopSource_rotate {X : Type} [DecidableEq X]
    (ha : Perturbation v 5 9 C D) (hb : Perturbation v' 5 9 C' D')
    (hv : ∀ j ∈ range 5, v j =ᶠ[𝓝 0] v' j ∘ R.op)
    {anchor : J → X} (x : X) (hp : R.Preserves (fun i => if anchor i = x then 1 else 0))
    (d : ℕ) : loopSource anchor v d x = loopSource anchor v' d x := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [PairWord.batch_origin,PairWord.batch_origin]
  have hr : 2*(n+1) ≤ 9+1 := by rw [mem_range] at hn; omega
  have he := (PairWord.rotate_batch ha hb (ha.terms m hm).test (hb.terms m hm).test
    (hv m hm) hv hp hr (fun b q => if d = m+b then PairWord.factor q else 0)).self_of_nhds
  simpa only [Function.comp_apply,map_zero] using he

end KS.Shell
