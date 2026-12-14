import KSRefinement.OmittedPower
import KSRefinement.AxialCut

/-!
# The rectangular Taylor sums and the stored degree list

Zero and linear jets are absent. The weighted tensor estimate controls
the cost of putting all winding translates back into the action.
-/
noncomputable section
namespace KS.Trial
open Iteration Rooted Axial Real Finset Block
open Cover (Site)
open scoped Classical
local instance loopDegrees : Fintype (Degree 5) := Fintype.ofFinite _

def cap (ℓ : ℕ) := 12 - 2*ℓ

def entryAt (F : Degree 5 → ℝ) (ℓ k : ℕ) :=
  if h : 2 ≤ k ∧ 2*ℓ+k ≤ 12 then F ⟨ℓ,k,h.1,h.2⟩ else 0

def nearTerm (μ R : ℝ) (U : Links) (v : Jets) (z : Site) :=
  entryAt (fun d => near μ R (v d) z U)

def wholeTerm (μ : ℝ) (U : Links) (v : Jets) (z : Site) :=
  entryAt (fun d => density μ (v d) z U)

theorem by_loop (t : ℝ) (F : Degree 5 → ℝ) :
    ∑ d : Degree 5, factor t d * F d =
      ∑ ℓ ∈ range 6, loopFactor t ℓ * ∑ k ∈ range (cap ℓ + 1), entryAt F ℓ k := by
  have hl : ∀ d ∈ (univ : Finset (Degree 5)), d.ell ∈ range 6 :=
    fun d _ => mem_range.mpr (Nat.lt_succ_of_le d.loop_le)
  rw [← sum_fiberwise_of_maps_to hl]
  apply sum_congr rfl
  intro ℓ _
  have hk : ∀ d ∈ univ.filter (fun d : Degree 5 => d.ell = ℓ), d.k ∈ range (cap ℓ + 1) := by
    intro d hd
    have he := (mem_filter.mp hd).2
    have := d.budget
    rw [mem_range,cap]
    omega
  rw [← sum_fiberwise_of_maps_to hk,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [entryAt]
  split
  next h =>
    let a : Degree 5 := ⟨ℓ,k,h.1,h.2⟩
    rw [sum_eq_single_of_mem a (by simp [a])]
    · rfl
    intro d hd hne
    simp only [mem_filter,mem_univ,true_and] at hd
    exact (hne (by cases d; simp_all [a])).elim
  next h =>
    rw [mul_zero]
    apply sum_eq_zero
    intro d hd
    simp only [mem_filter,mem_univ,true_and] at hd
    exact (h (hd.1 ▸ hd.2 ▸ And.intro d.minDeg d.budget)).elim

theorem root_by_loop (t μ : ℝ) (U : Links) (v : Jets) (z : Site) :
    root μ t U v z =
      ∑ ℓ ∈ range 6, loopFactor t ℓ * ∑ k ∈ range (cap ℓ + 1), wholeTerm μ U v z ℓ k :=
  by_loop t (fun d => density μ (v d) z U)

def JetBound (v : Jets) (B : ℝ) := ∀ d, ‖v d‖ * amplitude^d.k ≤ B

theorem restore_term {μ B R : ℝ} {v : Jets} (hm : 0 < μ) (hB : 0 ≤ B) (hv : JetBound v B)
    (U : Links) (z : Site) (ℓ k : ℕ) :
    |nearTerm μ R U v z ℓ k - wholeTerm μ U v z ℓ k| ≤ B * exp (-μ*R) := by
  unfold nearTerm wholeTerm entryAt
  split
  next h =>
    let d : Degree 5 := ⟨ℓ,k,h.1,h.2⟩
    rw [abs_sub_comm]
    exact (restore hm R (v d) z U).trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (hv d) (exp_pos _).le))
  simp only [sub_zero,abs_zero]
  positivity

theorem uniform_jet {S : Schedule} (A : Interaction S) (h : A.Regular) :
    ∃ B : ℝ, 0 < B ∧ ∀ r, JetBound (A.atRatio r) B := by
  obtain ⟨B,hB,hv⟩ := A.initial h
  have ha : 1 ≤ amplitude := (color_uniform 0).choose_spec.1
  have hp := amplitude_pos
  refine ⟨B * amplitude^12,by positivity,fun r d => ?_⟩
  exact mul_le_mul (hv _ _) (pow_le_pow_right₀ ha (by have := d.budget; omega))
    (by positivity) hB.le

end KS.Trial
