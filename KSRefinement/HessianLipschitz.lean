import KSRefinement.DecayRows

/-!
# A mean value estimate with spatial weights

A change of the Hessian can be controlled in row norm by the
supremum norm of the displacement, with no sum over displacements.
-/
noncomputable section
namespace KS.Flat
open Decay Finset Real
open scoped Matrix Classical

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {n : ℕ} {η C G : ℝ} {f : (I → ℝ) → ℝ} {x y : I → ℝ}
  {s : Set (I → ℝ)}

omit [DecidableEq I] in
theorem iterated_slope (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (m : Fin n → (I → ℝ)) :
    let F := fun v => iteratedFDeriv ℝ n f v m
    DifferentiableAt ℝ F x ∧ ∀ u, fderiv ℝ F x u =
      iteratedFDeriv ℝ (n+1) f x (Fin.cons u m) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := by
    rw [← differentiableWithinAt_univ,← iteratedFDerivWithin_univ]
    exact (hf.contDiffWithinAt (s := Set.univ)).differentiableWithinAt_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_succ_self n) (by simpa using uniqueDiffOn_univ (𝕜 := ℝ) (E := I → ℝ))
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => I → ℝ) ℝ m
  have he := L.hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨he.differentiableAt,?_⟩
  intro u
  change fderiv ℝ (L ∘ iteratedFDeriv ℝ n f) x u = _
  rw [he.fderiv,iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem slot_change (hs : Convex ℝ s) (hf : ∀ v ∈ s, ContDiffAt ℝ (↑(n+1 : ℕ)) f v)
    (hc : 0 ≤ C) (hh : ∀ v ∈ s, SlotDecay p η C (n+1) f v)
    (hx : x ∈ s) (hy : y ∈ s) (m : Fin n → (I → ℝ)) (a b : Fin n) {i j : I}
    (ha : m a = unit i) (hb : m b = unit j) :
    ‖iteratedFDeriv ℝ n f y m - iteratedFDeriv ℝ n f x m‖ ≤
      C * exp (-η*dist (p i) (p j)) * (∏ l, ‖m l‖) * ‖y-x‖ := by
  have hd (v) (hv : v ∈ s) := iterated_slope (hf v hv) m
  refine hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun v => iteratedFDeriv ℝ n f v m) (fun v hv => (hd v hv).1) ?_ hx hy
  intro v hv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [(hd v hv).2]
  refine (hh v hv (Fin.cons u m) a.succ b.succ i j (by simpa) (by simpa)).trans_eq ?_
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  ring

theorem hessian_change (hs : Convex ℝ s) (hf : ∀ v ∈ s, ContDiffAt ℝ 3 f v)
    (hc : 0 ≤ C) (hh : ∀ v ∈ s, SlotDecay p (2*η) C 3 f v)
    (hg : GrowthAt p η G) (hx : x ∈ s) (hy : y ∈ s) :
    ExpRows p p η (C*G*‖y-x‖) (hessian f y - hessian f x) := by
  rw [mul_right_comm]
  refine rows_of_entries hg (by positivity) fun i j => ?_
  have he := slot_change hs (n := 2) hf hc hh hx hy ![unit i,unit j] 0 1
    (i := i) (j := j) rfl rfl
  rw [mul_right_comm C]
  simpa only [Matrix.sub_apply,hessian,iteratedFDeriv_two_apply,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,unit_norm,mul_one,Real.norm_eq_abs] using he

theorem grad_change (hs : Convex ℝ s) (hf : ∀ v ∈ s, ContDiffAt ℝ 2 f v)
    (hc : 0 ≤ C) (hh : ∀ v ∈ s, SlotDecay p η C 2 f v) (hx : x ∈ s) (hy : y ∈ s) :
    ‖gradVec f y - gradVec f x‖ ≤ C*‖y-x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he := slot_change hs (n := 1) hf hc hh hx hy (fun _ => unit i) 0 0 rfl rfl
  simpa only [Pi.sub_apply,gradVec,iteratedFDeriv_one_apply,unit_norm,prod_const_one,
    dist_self,mul_zero,exp_zero,mul_one] using he

end KS.Flat
