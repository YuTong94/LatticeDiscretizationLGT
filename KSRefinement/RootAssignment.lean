import KSRefinement.TaylorDiagonal

/-!
# Root assignments for the diagonal of the triangular recursion

These local hypotheses concern the actual field functions before
background truncation. No degree-k identity or product estimate is
required. All ray constants can depend on the chosen field and root.
-/

noncomputable section
namespace KS.Envelope
open Filter Topology Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
  {H : Form E k} {l : E} {f h : ℝ → ℝ}

/-- At a positive loop order the classical evaluation point is common.
Every source of lower loop order cancels in the difference. -/
def Inherited (H : Form E k) (l : E) (f h : ℝ → ℝ) : Prop :=
  ∃ (R B J : ℝ) (p : E → ℝ), 0 ≤ R ∧ Leading R J p H ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x : E,
      ‖x‖ ≤ R*t ∧ ‖t • l‖ ≤ R*t ∧ ‖x - t • l‖ ≤ B*t^2 ∧ f t - h t = p x

theorem Inherited.remainder (hk : 1 ≤ k) (hc : Inherited H l f h) :
    Remainder k (fun t => f t - h t - t^k * H.diag l) := by
  obtain ⟨R,B,J,p,hr,hp,hh⟩ := hc
  refine ⟨J*R + H.bound R*B,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht₀ ht₁
  obtain ⟨x,hx,hl,hd,he⟩ := ht
  rw [he]
  exact hp.substitute hr hk (le_of_lt ht₀) (le_of_lt ht₁) hx hl hd

/-- At classical order P is the total perturbation. Its order is
controlled by summing the leading terms of the fine roots. The parameter
u follows the interpolation of (14) for each of the two input energies. -/
def ClassicalChange (H : Form E k) (l : E) (f h : ℝ → ℝ) : Prop :=
  ∃ (R B J K A g : ℝ) (δ p P : E → ℝ), 0 ≤ R ∧ 0 < g ∧
    Leading R J p H ∧ Order R 2 K δ ∧ Order R (k-1) A P ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (q : E → ℝ) (X Y : ℝ → E),
      ‖t • l‖ ≤ R*t ∧
      (∀ u ∈ Icc (0:ℝ) 1, ‖X u‖ ≤ R*t) ∧ (∀ u ∈ Icc (0:ℝ) 1, ‖Y u‖ ≤ R*t) ∧
      (∀ u ∈ Icc (0:ℝ) 1, ‖X u - t • l‖ ≤ B*t^2) ∧
      (∀ u ∈ Icc (0:ℝ) 1, g * ‖Y u-X u‖^2 ≤ u * (P (X u) - P (Y u))) ∧
      ContinuousOn (fun u => δ (Y u) + p (Y u)) (Icc 0 1) ∧
      ContinuousOn (fun u => δ (X u)) (Icc 0 1) ∧
      f t = q (Y 0) + (∫ u in (0:ℝ)..1, δ (Y u) + p (Y u)) ∧
      h t = q (X 0) + (∫ u in (0:ℝ)..1, δ (X u))

theorem ClassicalChange.remainder (hk : 3 ≤ k) (hc : ClassicalChange H l f h) :
    Remainder k (fun t => f t - h t - t^k * H.diag l) := by
  obtain ⟨R,B,J,K,A,g,δ,p,P,hr,hg,hp,hδ,hP,hh⟩ := hc
  refine ⟨(K + (H.bound R + J))*(A/g) + (J*R + H.bound R*B),?_⟩
  filter_upwards [hh,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht₀ ht₁
  obtain ⟨q,X,Y,hl,hx,hy,hd,hgap,h₁,h₀,hf,he⟩ := ht
  rw [hf,he]
  exact root_variation q hp hr hk hg hδ hP (le_of_lt ht₀) (le_of_lt ht₁)
    hl hx hy hd hgap h₁ h₀

end KS.Envelope

namespace KS.Rooted.Hierarchy
open Envelope Iteration

variable {ι Child L : Type} [Fintype Child] {r : L → ℕ} {μ s C : ℝ} {p J : ℕ}
  (H : Hierarchy ι Child L r μ s C) (d : Degree J) (hp : 2 ≤ p) (a : ι) (m : ℕ)

/-- Input v, actual output w and the output u from strictly earlier
input terms. These coefficients are obtained from the assigned functions. -/
def Assignment (v w u : Coeff L d.k) : Prop :=
  Symmetric v ∧ ∃ F G : Child → Ambient L → ℝ → ℝ,
    IsCoefficient H.decay r (grouped (s := s) d F) w ∧
    IsCoefficient H.decay r (grouped (s := s) d G) u ∧
    ∀ z c, (if d.ell = 0 then ClassicalChange else Inherited)
      (form H.decay p r d.k v) (H.linearized hp a m c z) (F c z) (G c z)

theorem Assignment.step (hd : ¬d.Gaussian) {v w u : Coeff L d.k}
    (h : H.Assignment d hp a m v w u) :
    w = H.D d a m v + u := by
  obtain ⟨hv,F,G,hw,hu,hc⟩ := h
  apply H.diagonal_identity d hp a m hv hw hu
  intro z c
  have h' := hc z c
  have hk := d.minDeg
  by_cases he : d.ell = 0
  · rw [ite_eq_left he] at h'
    exact h'.remainder (by unfold Degree.Gaussian at hd; omega)
  rw [ite_eq_right he] at h'
  exact h'.remainder (by omega)

end KS.Rooted.Hierarchy
