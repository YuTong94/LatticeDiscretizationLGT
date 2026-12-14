import KSRefinement.HeatInterpolation

/-!
# Uniform short-time control of the potential increment at fixed volume

The continuous family of rows |V(U)-V(·)| is compact. Strong
continuity and contraction imply uniform convergence on this family.
At the starting configuration every row has value zero.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Topology Filter

variable {N : ℕ} [NeZero N] {G a t s : ℝ} {hG : 0 < G} (B : Family N hG a)

theorem dominated (ht : 0 ≤ t) {f g : CF N} (h : ∀ U, ‖f U‖ ≤ (g U).re) (U : Config N) :
    ‖B.S t f U‖ ≤ (B.S t g U).re := by
  apply by_phase (B.positive ht (fun V => (norm_nonneg _).trans (h V)) U)
  intro c
  have hr (z : ℂ) : ((‖c‖:ℂ)*z).re = ‖c‖*z.re := by simp [Complex.mul_re]
  have hh : 0 ≤ (B.S t (((‖c‖:ℝ):ℂ) • g + c • f) U).re := by
    apply B.positive ht
    intro V
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      Complex.add_re,hr]
    linarith only [phase_bound c (f V) (h V)]
  simp only [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Complex.add_re,hr] at hh
  linarith only [hh]

theorem strong_compact {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : C(X,CF N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 δ, ∀ x, dist (B.S s (f x)) (f x) ≤ ε := by
  have hd : 0 < ε/3 := by positivity
  let W := fun x : X => f ⁻¹' Metric.ball (f x) (ε/3)
  obtain ⟨r,hr⟩ := isCompact_univ.elim_finite_subcover W
    (fun _ => Metric.isOpen_ball.preimage f.continuous) (fun x _ => mem_iUnion.mpr
      ⟨x,Metric.mem_ball_self hd⟩)
  have hh : ∀ᶠ s in 𝓝[≥] (0:ℝ), ∀ x ∈ r, dist (B.S s (f x)) (f x) < ε/3 := by
    apply (eventually_all_finset _).mpr
    intro x _
    simpa only [B.initial] using Metric.tendsto_nhds.mp
      (B.strong (f x) 0 left_mem_Ici) _ hd
  obtain ⟨d,hpos,h⟩ := Metric.mem_nhdsWithin_iff.mp hh
  refine ⟨d/2,by positivity,fun s hs x => ?_⟩
  have hin : s ∈ Metric.ball (0:ℝ) d ∩ Ici 0 := by
    refine ⟨?_,hs.1⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith only [hs.2,hpos]
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hr (mem_univ x))
  obtain ⟨hm,hxy⟩ := mem_iUnion.mp hy
  have he : dist (f x) (f y) < ε/3 := hxy
  have h₁ := (B.dist_le hs.1 (f x) (f y)).trans_lt he
  have h₂ := h hin y hm
  linarith only [dist_triangle (B.S s (f x)) (B.S s (f y)) (f x),
    dist_triangle (B.S s (f y)) (f y) (f x),h₁,h₂,(dist_comm _ _).trans_lt he]

def increment (N : ℕ) [NeZero N] (G a : ℝ) : C(Config N,CF N) :=
  ContinuousMap.curry (⟨fun p => (‖valCF N G a p.1 - valCF N G a p.2‖ : ℂ),
    Complex.continuous_ofReal.comp ((((valCF N G a).continuous.comp continuous_fst).sub
      ((valCF N G a).continuous.comp continuous_snd)).norm)⟩ : CK N)

theorem increment_apply (U V : Config N) :
    increment N G a U V = (‖valCF N G a U - valCF N G a V‖ : ℂ) := rfl

theorem increment_zero (U : Config N) : increment N G a U U = 0 := by simp [increment_apply]

theorem small_increment {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 δ, ∀ U, (B.S s (increment N G a U) U).re ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := B.strong_compact (increment N G a) hε
  refine ⟨δ,hδ,fun s hs U => ?_⟩
  have hb := h s hs U
  rw [dist_eq_norm] at hb
  have he := ((B.S s (increment N G a U)-increment N G a U).norm_coe_le_norm U).trans hb
  rw [ContinuousMap.sub_apply,increment_zero,sub_zero] at he
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans he)

end KS.Hamiltonian.Poly.Family
