import KSRefinement.HaarSplit
import KSRefinement.TreeGrid

/-!
# Exact Haar law of the links remaining after tree fixing

The index set is the complement of the internal tree on the torus.
Both the projections of free links and the insertion of identity on
the tree are explicit, measurable maps.
-/
noncomputable section
namespace KS.Cube
open Grid Torus HaarSplit MeasureTheory Wilson
open scoped Classical

set_option synthInstance.maxSize 1024

abbrev Free (N T s : ℕ) := {e : Bond N T // ¬isTree s e}
abbrev FreeLinks (N T s : ℕ) := Free N T s → SU2

variable {N T s : ℕ}

def takeFree (s : ℕ) (U : SpaceTime N T) : FreeLinks N T s :=
  free (isTree s) ((chart N T).read (gridFix s U))

def insertFree (X : FreeLinks N T s) : SpaceTime N T :=
  (chart N T).pack fun e => if h : isTree s e then 1 else X ⟨e,h⟩

theorem cont_takeFree (N T s : ℕ) : Continuous (takeFree (N := N) (T := T) s) :=
  continuous_pi fun e => (continuous_apply e.val).comp
    ((chart N T).cont.comp (grid_cont N T s))

theorem cont_insertFree (N T s : ℕ) : Continuous (insertFree (N := N) (T := T) (s := s)) := by
  apply (chart N T).cont_back.comp
  refine continuous_pi fun e => ?_
  by_cases h : isTree s e
  · simp only [dite_eq_left h]
    exact continuous_const
  simp only [dite_eq_right h]
  exact continuous_apply _

def leftFrame (s : ℕ) (X : Bond N T → SU2) (e : Bond N T) :=
  frame s (lift ((chart N T).pack X)) (site e.1)
def rightFrame (s : ℕ) (X : Bond N T → SU2) (e : Bond N T) :=
  (frame s (lift ((chart N T).pack X)) (Cover.step (site e.1) e.2))⁻¹

theorem leftFrame_cont (s N T : ℕ) : Continuous (leftFrame (N := N) (T := T) s) :=
  continuous_pi fun e => (continuous_apply (site e.1)).comp
    ((frame_cont s).comp (continuous_lift.comp (chart N T).cont_back))

theorem rightFrame_cont (s N T : ℕ) : Continuous (rightFrame (N := N) (T := T) s) :=
  continuous_pi fun e => ((continuous_apply (Cover.step (site e.1) e.2)).comp
    ((frame_cont s).comp (continuous_lift.comp (chart N T).cont_back))).inv

variable [NeZero N] [NeZero T]

theorem reinsert (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) (U : SpaceTime N T) :
    insertFree (takeFree s U) = gridFix s U := by
  apply (chart N T).inj
  rw [insertFree,(chart N T).read_pack]
  funext e
  by_cases h : isTree s e
  · rw [dite_eq_left h,chart_tree hs hn ht U e h]
  rw [dite_eq_right h]
  rfl

theorem free_fixed (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) (X : FreeLinks N T s) :
    Fixed s (lift (insertFree X)) := by
  rintro ⟨x,i⟩ hi
  have he : isTree s (project N T x,i) :=
    (isTree_of_project hs hn ht (project_site _) i).mpr hi
  change (chart N T).read (insertFree X) (project N T x,i) = 1
  rw [insertFree,(chart N T).read_pack,dite_eq_left he]

theorem take_insert (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) (X : FreeLinks N T s) :
    takeFree s (insertFree X) = X := by
  have he : gridFix s (insertFree X) = insertFree X := by
    rw [gridFix,fixed_eq hs (free_fixed hs hn ht X),sample_lift]
  funext i
  rw [takeFree,he,free,insertFree,(chart N T).read_pack,dite_eq_right i.2]

theorem frame_dep (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (X Y : Bond N T → SU2) (he : ∀ i, isTree s i → X i = Y i) :
    leftFrame s X = leftFrame s Y ∧ rightFrame s X = rightFrame s Y := by
  have hg := pack_frame_congr hs hn ht he
  exact ⟨funext fun e => congrFun hg _,funext fun e => congrArg Inv.inv (congrFun hg _)⟩

theorem free_update (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) :
    takeFree (N := N) (T := T) s =
      free (isTree s) ∘ update (isTree s) (leftFrame s) (rightFrame s) ∘ (chart N T).read := by
    funext U i
    simp only [Function.comp_apply,takeFree,free,update,mix,ite_eq_right i.2,Pi.mul_apply,
      leftFrame,rightFrame,(chart N T).pack_read,chart_site,grid_lift hs hn ht,fixed,Axial.gauge]

theorem free_haar (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) :
    MeasurePreserving (takeFree (N := N) (T := T) s) (productHaar N T) (RP.Cut.law (Free N T s)) := by
  let := product_left N T
  have hp := update_preserves (isTree s) (leftFrame_cont s N T) (rightFrame_cont s N T)
    (frame_dep hs hn ht)
  rw [free_update hs hn ht]
  exact (free_preserves (isTree s)).comp (hp.comp ((chart N T).read_preserves (productHaar N T)))

theorem tree_haar (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) :
    (productHaar N T).map (gridFix s) =
      (RP.Cut.law (Free N T s)).map insertFree := by
  rw [← (free_haar hs hn ht).map_eq,Measure.map_map (cont_insertFree _ _ _).measurable
    (cont_takeFree _ _ _).measurable,show insertFree ∘ takeFree (N := N) (T := T) s =
      gridFix s from funext (reinsert hs hn ht)]

end KS.Cube
