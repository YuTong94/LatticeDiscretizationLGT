import KSRefinement.BlockChildren

/-!
# Evaluating one unrestricted angular child

Use all columns on periodic probes of arbitrary bounded fields.
For independent test fields the tree columns can be discarded
when comparing with the prescribed diagonal operator.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology Rooted Iteration Finset
open Cover (Edge Field Component Site Child)
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {c μ : ℝ} {k m i n : ℕ} {d : Degree 5}

theorem probe_channel (x : LogField) (a : Fin 3) : Slab.boundedField (channel x a) :=
  ⟨‖x‖,norm_nonneg _,fun e => lp.norm_apply_le_norm (by simp) x (e,a)⟩

theorem color_sum {T : Edge → Edge → ℝ} {x : LogField} {b : ℝ} {e : Component}
    (h : HasSum (fun j => T e.1 j * channel x e.2 j) b) :
    HasSum (fun j => Cover.color T e j * x j) b := by
  have hi : Function.Injective (fun a : Edge => (a,e.2)) :=
    fun _ _ he => congrArg Prod.fst he
  refine (hi.hasSum_iff ?_).mp ?_
  · intro j hj
    have he : e.2 ≠ j.2 := fun h' => hj ⟨j.1,Prod.ext rfl h'⟩
    simp only [Cover.color,ite_eq_right he,zero_mul]
  simpa only [Cover.color,Function.comp_def,ite_true,channel] using h

def unrestricted (S : Schedule) :=
  (Block.comparing S.short.1 S.grouping Block.logRatio).hierarchy S.positive S.G.strip

theorem unrestricted_row (S : Schedule) (m : ℕ) (a : Child S.s) :
    (unrestricted S).lift (finer m) 0 0 (fun _ => a) =
      Cover.color (Cover.rooted (Cover.move a (Block.angles (2^m) S.s S.c))) := by
  change Cover.color (Cover.rooted (Cover.move (Cover.box 1 (fun _ => a))
    (Block.angles (2^logRatio (finer m)*S.s^0) (S.s^1) S.c))) = _
  unfold Cover.move
  simp only [Cover.offset_single,Block.logRatio_finer,pow_zero,mul_one,pow_one]

theorem unrestricted_sum (S : Schedule) (m i : ℕ) (a : Child S.s) (x : LogField) (e : Component) :
    HasSum (fun j => (unrestricted S).lift (finer m) 0 0 (fun _ => a) e j * periodicProbe i x j)
      (treeRow (Cover.anchor a) e (tangentMinimum S.c S.k m i x)) := by
  rw [unrestricted_row,tangent_row S.short.1]
  apply color_sum
  apply Cover.hasSum_tree
  intro j
  exact Block.angular_sum S.short.1 (by positivity) S.G.scale
    (probe_channel (periodicProbe i x) e.2) (Cover.shift (Cover.anchor a) j)

theorem unrestricted_field (S : Schedule) (m i : ℕ) (a : Child S.s) (x : LogField) :
    ((unrestricted S).estimate (finer m) 0 0 (fun _ => a)).field (p := 2) le_rfl
        (periodicProbe i x) = treeDifferential (Cover.anchor a) (tangentMinimum S.c S.k m i x) := by
  apply lp.ext
  funext e
  apply mul_left_cancel₀ (growth_pos 2 Cover.radius e).ne'
  rw [treeDifferential_apply]
  exact (((unrestricted S).estimate (finer m) 0 0 (fun _ => a)).field_sum
    le_rfl _ e).unique (unrestricted_sum S m i a x e)

theorem child_evaluation (S : Schedule) (m i : ℕ) (a : Child S.s) (x : LogField)
    (hn : 0 < n) (v : Coeff Component n) :
    tangentDensity S.positive v (Cover.anchor a) (tangentMinimum S.c S.k m i x) =
      form S.positive 0 Cover.radius n
        ((unrestricted S).along hn (finer m) 0 0 (fun _ => a) v)
        (fun _ => periodicProbe i x) := by
  rw [Hierarchy.along,((unrestricted S).estimate (finer m) 0 0 (fun _ => a)).substitute
    (p := 2) le_rfl]
  simp only [unrestricted_field,tangentDensity]

end KS.Tile.ShellChart
