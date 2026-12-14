import KSRefinement.InverseDecay
import KSRefinement.Windows
import KSRefinement.Chart
import KSRefinement.FlatGap
import KSRefinement.JetBound

/-!
# One localization radius and one chart size for every refinement

The gap at the flat field follows from curl control and the fillings. The
local comparison may lose a power of the window size. Its coefficient and the
bounds on the forward Hessian and third derivatives may depend polynomially
on the incoming Taylor coefficients. First bound these coefficients at all
depths. Then choose a window size M, then a chart radius ρ. The same parameters
control the initial matrix, a displacement to the minimum, a second
displacement, and the positive weighted average along the latter segment.
-/

noncomputable section
namespace KS.Decay
open Real Finset

/-- Bounds on the four errors, in the order needed in the proof. -/
structure Budget (g μ D M ρ : ℝ) (p : ℕ) : Prop where
  radius : 0 < M
  small : 0 < ρ
  ims : 8*64*D / (M^2*μ^2) ≤ g/4
  near : D * ((1+M)^p * ρ + exp (-μ*M)) ≤ g/4
  move : D * ρ ≤ g/8

variable {g μ D M ρ γ A B C δ r : ℝ} {p : ℕ}

theorem choose_budget (hg : 0 < g) (hμ : 0 < μ) (hD : 0 < D) (p : ℕ) :
    ∃ M ρ, Budget g μ D M ρ p := by
  let t := 1 + 2048*D/g
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h₁ : 2048*D ≤ g*t := by
    rw [show t = 1 + 2048*D/g by rfl, mul_add, mul_div_cancel₀ _ hg.ne']
    linarith
  let M := t/μ
  have hM : 0 < M := div_pos ht' hμ
  have hprod : μ * M = t := mul_div_cancel₀ _ hμ.ne'
  have hpow : 1 ≤ (1 + M)^p := one_le_pow₀ (by linarith)
  have hw : 0 < D * (1+M)^p := by positivity
  let ρ := g/8 / (D * (1+M)^p)
  have hρ : 0 < ρ := div_pos (by positivity) hw
  have heq : D * (1+M)^p * ρ = g/8 := mul_div_cancel₀ _ hw.ne'
  refine ⟨M, ρ, hM, hρ, ?_, ?_, ?_⟩
  · rw [show M^2*μ^2 = t^2 by rw [← mul_pow, mul_comm M μ, hprod]]
    apply (div_le_iff₀ (by positivity : 0 < t^2)).mpr
    have hx : 2048 * D ≤ g*t^2 := h₁.trans
      (mul_le_mul_of_nonneg_left (show t ≤ t^2 by nlinarith) hg.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact le_trans (le_of_eq (by ring)) hx
  · have hexp : t ≤ exp t := by linarith [add_one_le_exp t]
    have ha : D * exp (-μ*M) ≤ g/8 := by
      rw [neg_mul, hprod, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos t)]
      linarith [mul_le_mul_of_nonneg_left hexp hg.le]
    rw [mul_add, ← mul_assoc, heq]
    linarith
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le hpow) hρ.le).trans_eq heq

variable {X : Type} [Fintype X] [PseudoMetricSpace X] [DecidableEq X]
  {H : Matrix X X ℝ}

omit [DecidableEq X] in
theorem Rows.enlarge (h : Rows μ C H) (hC : C ≤ D) : Rows μ D H :=
  fun i => (h i).trans hC

omit [DecidableEq X] [PseudoMetricSpace X] in
theorem Gap.lower (h : Gap g H) (hle : r ≤ g) : Gap r H :=
  fun v => (mul_le_mul_of_nonneg_right hle (show 0 ≤ mass v from
    sum_nonneg (fun _ _ => sq_nonneg _))).trans (h v)

/-- Local forward estimates for the constrained classical phase.
H t is the Hessian along a segment from the origin to the minimum.
Q t is the Hessian on a segment starting at that minimum.
The local reference matrix may depend on the center and its gauge. -/
structure ChartInput (H Q : ℝ → Matrix X X ℝ)
    (γ A B μ C M δ r : ℝ) (p : ℕ) where
  flat : X → Matrix X X ℝ
  geometry : ∀ a, FlatGeometry (flat a) γ A B
  flat_symm : ∀ a i j, flat a i j = flat a j i
  rows : Rows μ C (H 0)
  near : ∀ a i, ∑ j, (if dist i a < M ∧ dist j a < M
      then |H 0 i j - flat a i j| else 0) ≤ C * ((1+M)^p * δ + exp (-μ*M))
  first : Segment H μ C r
  second : Segment Q μ C r
  join : Q 0 = H 1

/-- The estimates are simultaneous along both segments. -/
def AtFour (P : Matrix X X ℝ → Prop) (H Q : ℝ → Matrix X X ℝ) : Prop :=
  P (H 0) ∧ P (H 1) ∧ P (Q 1) ∧ P (morseAverage Q)

omit [Fintype X] [PseudoMetricSpace X] [DecidableEq X] in
theorem AtFour.map {P R : Matrix X X ℝ → Prop} {H Q : ℝ → Matrix X X ℝ}
    (h : AtFour P H Q) (f : ∀ K, P K → R K) : AtFour R H Q :=
  ⟨f _ h.1, f _ h.2.1, f _ h.2.2.1, f _ h.2.2.2⟩

def flatGap (γ A B : ℝ) := min 1 (γ / (A*B))

/-- Localize at zero, then use the third derivative twice. No inverse estimate
enters this result. -/
theorem ChartInput.forward {H Q : ℝ → Matrix X X ℝ}
    (d : ChartInput H Q γ A B μ C M δ r p)
    (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B) (hμ : 0 < μ)
    (b : Budget (flatGap γ A B) μ D M ρ p)
    (hdbl : ∀ i j : X, ((univ.filter fun a => dist i a < M).card : ℝ) ≤
      64 * ((univ.filter fun a => dist j a < M/2).card : ℝ))
    (hC : C ≤ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ ρ) (hr : 0 ≤ r) (hr' : r ≤ ρ) :
    AtFour (fun K => (∀ i j, K i j = K j i) ∧ Gap (flatGap γ A B / 4) K ∧
      Rows μ (D + flatGap γ A B) K) H Q := by
  let g := flatGap γ A B
  have hg : 0 < g := lt_min one_pos (div_pos hγ (mul_pos hA hB))
  have hM := b.radius
  have hc := d.first.nonneg
  have hD := hc.trans hC
  have h₀ := d.first.symm 0 ⟨le_rfl, zero_le_one⟩
  have hnear : C * ((1+M)^p * δ + exp (-μ*M)) ≤ g/4 := by
    apply le_trans _ b.near
    exact mul_le_mul hC (add_le_add (mul_le_mul_of_nonneg_left hδ' (by positivity)) le_rfl)
      (by positivity) hD
  have hbase : Gap (g/2) (H 0) :=
    ball_half_gap hμ (by norm_num) hM h₀ (d.rows.enlarge hC) hdbl d.flat
      (fun a => (d.geometry a).gap hγ hA hB) d.flat_symm d.near hnear b.ims
  have hmove : C*r ≤ g/8 := (mul_le_mul hC hr' hr hD).trans b.move
  have hm := d.first.endpoint hμ.le hr d.rows hbase
  have hm' := hm
  rw [← d.join] at hm'
  have he := d.second.endpoint hμ.le hr hm'.1 hm'.2
  have hv := d.second.average hμ.le hr hm'.1 hm'.2
  change AtFour (fun K => (∀ i j, K i j = K j i) ∧ Gap (g/4) K ∧ Rows μ (D+g) K) H Q
  exact ⟨⟨h₀, hbase.lower (by linarith), d.rows.enlarge (by linarith)⟩,
    ⟨d.first.endpoint_symm, hm.2.lower (by linarith), hm.1.enlarge (by linarith)⟩,
    ⟨d.second.endpoint_symm, he.2.lower (by linarith), he.1.enlarge (by linarith)⟩,
    ⟨d.second.average_symm, hv.2.lower (by linarith), hv.1.enlarge (by linarith)⟩⟩

end KS.Decay
