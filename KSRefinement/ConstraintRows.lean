import KSRefinement.ContractRows

/-!
# Uniform matrix estimates for the multiplier correction
-/
noncomputable section
namespace KS.Flat
open Axial Decay Metric
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {r H L : ℝ}

structure FormControl (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (r H L : ℝ) : Prop where
  rows : ∀ x : Source N T k → ℝ, ‖x‖ ≤ r → ∀ w,
    ExpRows (finePos N T k) (finePos N T k) 1 (H * ‖w‖) (constraintForm (hard N T k B) x w)
  change : ∀ x y : Source N T k → ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ w v,
    ExpRows (finePos N T k) (finePos N T k) 1 (H * ‖v-w‖ + L*‖y-x‖*‖w‖)
      (constraintForm (hard N T k B) y v - constraintForm (hard N T k B) x w)

theorem form_control (k : ℕ) :
    ∃ r H L : ℝ, 0 < r ∧ 0 < H ∧ 0 < L ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular r B → FormControl N T k B r H L := by
  obtain ⟨r,hr,hd⟩ := hard_derivatives k
  obtain ⟨A,ha,h2⟩ := hd 2
  obtain ⟨D,hd',h3⟩ := hd 3
  obtain ⟨G,hg,hq⟩ := coarse_growth zero_lt_one
  obtain ⟨F,hf,hp⟩ := fine_growth k zero_lt_one
  have he : 0 < pairCost F G := by unfold pairCost; positivity
  refine ⟨r,pairCost F G*A,pairCost F G*D,hr,mul_pos he ha,mul_pos he hd',?_⟩
  intro N T _ _ B hb
  let f := hard N T k B
  let U := iteratedFDeriv ℝ 2 f
  have hh (x : Source N T k → ℝ) (hx : ‖x‖ ≤ r) := h2 N T B hb x hx
  have hu (x : Source N T k → ℝ) (hx : ‖x‖ ≤ r) := hard_pair (hh x hx).1
  have hw (x : Source N T k → ℝ) (hx : ‖x‖ ≤ r) :=
    (hu x hx).rows (hp N T) (hq N T) hg.le ha.le (hh x hx).2
  constructor
  · intro x hx w
    rw [form_eq (hh x hx).1]
    exact hw x hx w
  intro x y hx hy w v
  have hv : ‖U y - U x‖ ≤ D*‖y-x‖ :=
    iterated_change (n := 2) (convex_closedBall 0 r)
      (fun a ha => h3 N T B hb a (mem_closedBall_zero_iff.mp ha))
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  have hl := ((hu y hy).sub (hu x hx)).rows (hp N T) (hq N T) hg.le (by positivity) hv w
  have ht := (hw y hy (v-w)).add hl
  rw [contract_difference,contract_sub,sub_add_sub_cancel] at ht
  rw [form_eq (hh y hy).1,form_eq (hh x hx).1,mul_assoc (pairCost F G) D]
  exact ht

end KS.Flat
