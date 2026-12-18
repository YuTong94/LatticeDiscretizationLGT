import KSRefinement.Energy
import KSRefinement.Euclidean
import KSRefinement.GlobalODE
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Global existence and uniqueness of the Wilson flow

The polynomial extension of the tangent projection uses
`⟪u,u⟫ • v - ⟪u,v⟫ • u`. It is orthogonal to u even off the unit sphere.
Multiplying by a smooth cutoff gives a bounded Lipschitz vector field while
preserving that orthogonality everywhere. Conservation of the individual
link norms ensures the physical solution never encounters the cutoff.
-/

noncomputable section
namespace KS.Energy
open Wilson Set
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem embed_injective : Function.Injective (embed (n := n)) := by
  intro U V h
  funext x i
  exact Subtype.ext (congrArg (fun A : Ambient n => A (x,i)) h)

omit [NeZero n] in
theorem continuous_embed : Continuous (embed (n := n)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Link n => Quaternion ℝ)).comp
  exact continuous_pi fun e => continuous_subtypeVal.comp
    ((continuous_apply e.2).comp (continuous_apply e.1))

theorem contDiff_transport {x y : Vertex n} (p : Path x y) :
    ContDiff ℝ 2 (fun A : Ambient n => transport A p) := by
  induction p with
  | nil x => exact contDiff_const
  | edge x i =>
    exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Link n => Quaternion ℝ) (x, i)).contDiff
  | rev p ih =>
    let : StarModule ℝ (Quaternion ℝ) :=
      ⟨fun r q => by rw [star_trivial r]; exact Quaternion.star_smul r q⟩
    exact (starL' ℝ (A := Quaternion ℝ)).contDiff.comp ih
  | join p q ihp ihq => exact ihp.mul ihq

theorem contDiff_ambientEnergy : ContDiff ℝ 2 (ambientEnergy (n := n)) := by
  let re : Quaternion ℝ →L[ℝ] ℝ :=
    ⟨QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1), Quaternion.continuous_re⟩
  exact ContDiff.sum (f := fun x (A : Ambient n) =>
    1 - (transport A (rectangle x 1 1)).re) fun x _ =>
      contDiff_const.sub (re.contDiff.comp (contDiff_transport (rectangle x 1 1)))

private def grad (A : Ambient n) :=
  (InnerProductSpace.toDual ℝ (Ambient n)).symm (fderiv ℝ ambientEnergy A)

private def field (a : ℝ) (A : Ambient n) : Ambient n :=
  (-(4 / a ^ 2)) • ((1 / 4 : ℝ) • (WithLp.equiv 2 _).symm (fun e : Link n =>
    ⟪A e, A e⟫ • grad A e - ⟪A e, grad A e⟫ • A e))

private theorem field_smooth (a : ℝ) : ContDiff ℝ 1 (field (n := n) a) := by
  have hg : ContDiff ℝ 1 (grad (n := n)) :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm.contDiff.comp
      (contDiff_ambientEnergy.fderiv_right (by norm_num))
  unfold field
  apply ContDiff.fun_smul contDiff_const
  apply ContDiff.fun_smul contDiff_const
  apply (contDiff_piLp 2).mpr
  intro e
  have he : ContDiff ℝ 1 (fun A : Ambient n => A e) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Link n => Quaternion ℝ) e).contDiff
  have hge := he.comp hg
  exact ((he.inner ℝ he).smul hge).sub ((he.inner ℝ hge).smul he)

private theorem field_perp (a : ℝ) (A : Ambient n) (e : Link n) :
    ⟪A e, field a A e⟫ = 0 := by
  unfold field
  rw [PiLp.smul_apply, PiLp.smul_apply]
  change ⟪A e, (-(4 / a ^ 2)) • ((1 / 4 : ℝ) •
    (⟪A e, A e⟫ • grad A e - ⟪A e, grad A e⟫ • A e))⟫ = 0
  rw [real_inner_smul_right, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

private theorem field_embed (a : ℝ) (U : Config n) :
    field a (embed U) = (-(4 / a ^ 2)) • gradient U := by
  unfold field gradient
  congr 2
  apply PiLp.ext
  intro e
  have h : ⟪embed U e, embed U e⟫ = 1 :=
    (Quaternion.inner_self _).trans (normSq_eq_one (U e.1 e.2))
  change ⟪embed U e, embed U e⟫ • grad (embed U) e -
    ⟪embed U e, grad (embed U) e⟫ • embed U e = _
  rw [h, one_smul]
  rfl

/-- One extension works for every initial configuration at the given mesh. -/
private theorem extension_exists (a : ℝ) :
    ∃ v : Ambient n → Ambient n, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧
      (∀ U, v (embed U) = (-(4 / a ^ 2)) • gradient U) ∧
      ∀ A e, ⟪A e, v A e⟫ = 0 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_embed (n := n)).continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Set.mem_univ _))
  let χ : ContDiffBump (0 : Ambient n) := ⟨C+1, C+2, by linarith, by linarith⟩
  have hχ : ContDiff ℝ 1 (χ : Ambient n → ℝ) := χ.contDiff
  refine ⟨(χ : Ambient n → ℝ) • field a, hχ.smul (field_smooth a),
    χ.hasCompactSupport.smul_right, ?_, ?_⟩
  · intro U
    have he : χ (embed U) = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hC U (Set.mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)
    change χ (embed U) • field a (embed U) = _
    rw [he, one_smul, field_embed]
  · intro A e
    change ⟪A e, χ A • field a A e⟫ = 0
    rw [real_inner_smul_right, field_perp, mul_zero]

private theorem conserved {v : Ambient n → Ambient n} (hv : ∀ A e, ⟪A e, v A e⟫ = 0)
    {u : ℝ → Ambient n} (hu : GlobalODE.SolvesOn v u (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (e : Link n) : ‖u t e‖ ^ 2 = ‖u 0 e‖ ^ 2 := by
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun r => ‖u r e‖ ^ 2) 0 (Ici 0) s := by
    let p := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Link n => Quaternion ℝ) e
    have d : HasDerivWithinAt (fun r => u r e) (v (u s) e) (Ici 0) s :=
      p.hasFDerivAt.comp_hasDerivWithinAt s (hu s hs)
    simpa only [hv, mul_zero] using d.norm_sq
  refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hd s hs).differentiableWithinAt) ?_ ht self_mem_Ici
  intro s hs
  rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ hs)]
  ext
  simp

/-- Any two trajectories satisfying the Wilson equation and starting from the
same link configuration agree, including at the initial endpoint. -/
theorem trajectory_unique (a : ℝ) (u w : ℝ → Config n) (he : u 0 = w 0)
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => embed (u r))
      ((-(4 / a ^ 2)) • gradient (u t)) (Ici 0) t)
    (hw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => embed (w r))
      ((-(4 / a ^ 2)) • gradient (w t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) : u t = w t := by
  obtain ⟨v,hc,hs,hv,_⟩ := extension_exists (n := n) a
  obtain ⟨_,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  apply embed_injective
  refine GlobalODE.unique (f := fun t => embed (u t)) (g := fun t => embed (w t))
    hK ?_ ?_ (congrArg embed he) ht
  · exact fun s hs => by simpa only [hv] using hu s hs
  · exact fun s hs => by simpa only [hv] using hw s hs

/-- The global solution is continuous in its initial data at each time.
For negative arguments we extend the flow by its value at zero. -/
theorem exists_continuous_flow (n : ℕ) [NeZero n] {a : ℝ} (ha : 0 < a) :
    ∃ Φ : Flow n, Solves a Φ ∧ ∀ t, Continuous (Φ t) := by
  obtain ⟨v,hc,hs,hv,hp⟩ := extension_exists (n := n) a
  obtain ⟨Φ,h₀,hΦ,hct⟩ := GlobalODE.exists_flow hc hs
  have hex (t : ℝ) (U : Config n) : ∃ V : Config n, embed V = Φ (max t 0) (embed U) := by
    let A := Φ (max t 0) (embed U)
    have hn (e : Link n) : Quaternion.normSq (A e) = 1 := by
      have h := conserved hp (hΦ (embed U)) (le_max_right t 0) e
      rw [h₀] at h
      rw [Quaternion.normSq_eq_norm_mul_self, ← sq]
      exact h.trans ((real_inner_self_eq_norm_sq _).symm.trans
        ((Quaternion.inner_self _).trans (normSq_eq_one (U e.1 e.2))))
    have hunit (e : Link n) : A e ∈ unitary (Quaternion ℝ) := by
      simp [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hn]
    exact ⟨fun x i => ⟨A (x,i), hunit _⟩, rfl⟩
  choose Ψ hΨ using hex
  refine ⟨Ψ, ⟨ha, ?_, ?_⟩, ?_⟩
  · intro U
    apply embed_injective
    rw [hΨ, max_self, h₀]
  · intro U s h
    have eq (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : embed (Ψ t U) = Φ t (embed U) :=
      (hΨ t U).trans (by rw [max_eq_left ht])
    rw [← hv, eq s h]
    exact (hΦ (embed U) s h).congr eq (eq s h)
  · intro t
    rw [(continuous_embed.isClosedEmbedding embed_injective).isEmbedding.continuous_iff]
    simpa only [Function.comp_def, hΨ] using (hct (max t 0)).comp continuous_embed

end KS.Energy
