import KSRefinement.Electric
import KSRefinement.FiniteRayleigh

/-!
# Coercivity from the first nonzero polynomial coefficient

The choice of the first degree is essential. Taking the inner product
with one word of that degree eliminates its lower-degree remainder and
determines the eigenvalue. Finite-dimensional diagonalization is used
only on invariant subspaces of a single cutoff.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Module ComplexConjugate
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]

def room (N d : ℕ) [NeZero N] : Submodule ℂ (core N) :=
  (F N d).comap (core N).subtype

instance finite_room (N d : ℕ) [NeZero N] : FiniteDimensional ℂ (room N d) := by
  let i : room N d →ₗ[ℂ] F N d :=
    ⟨⟨fun p => ⟨p.val.val,p.property⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact FiniteDimensional.of_injective i (fun _ _ he =>
    Subtype.ext (Subtype.ext (show _ = _ from congrArg (fun z : F N d => z.val) he)))

theorem exists_word {p q : core N} {d : ℕ} (hq : q.val ∈ F N d) (hn : ⟪p,q⟫_ℂ ≠ 0) :
    ∃ w : Word N, w.length ≤ d ∧ ⟪p,basisWord w⟫_ℂ ≠ 0 := by
  by_contra! h
  apply hn
  exact span_cut (P := fun q => ⟪p,q⟫_ℂ = 0) h (inner_zero_right _)
    (fun a b ha hb => by simp only [inner_add_right,ha,hb,add_zero])
    (fun c q hq => by rw [inner_smul_right p q c,hq,mul_zero]) q hq

theorem K_nil (G : ℝ) : K (N := N) G (basisWord []) = 0 := by
  apply rep_inj
  dsimp only
  rw [K_rep,basisWord_rep]
  have hz : electric G (1 : Wave N) = 0 := electric_const G 1
  exact hz.trans (map_zero (repL N)).symm

theorem eigen_cost {G r : ℝ} {p : core N} {n : ℕ}
    (hp : p.val ∈ F N n) (hp0 : p ≠ 0) (he : K G p = (r : ℂ) • p) :
    ∃ w : Word N, w.length ≤ n ∧ ⟪p,basisWord w⟫_ℂ ≠ 0 ∧ r = cost G w := by
  classical
  let B := fun d => ∃ q : core N, q.val ∈ F N d ∧ ⟪p,q⟫_ℂ ≠ 0
  have hn : B n := ⟨p,hp,inner_self_ne_zero.mpr hp0⟩
  have hex : ∃ d, B d := ⟨n,hn⟩
  obtain ⟨q,hq,hq'⟩ := Nat.find_spec hex
  obtain ⟨w,hw,hw'⟩ := exists_word hq hq'
  refine ⟨w,hw.trans (Nat.find_min' hex hn),hw',?_⟩
  have hlow : ⟪p,K G (basisWord w) - (cost G w : ℂ) • basisWord w⟫_ℂ = 0 := by
    cases w with
    | nil => simp [K_nil,cost,hits,weight]
    | cons l w =>
      by_contra h
      exact Nat.find_min hex (lt_of_lt_of_le (Nat.sub_lt (by simp) one_pos) hw)
        ⟨_,lower_degree G _,h⟩
  rw [inner_sub_right, ← K_symmetric G, he, inner_smul_left p _ (r : ℂ), inner_smul_right p _ (cost G w : ℂ),
    Complex.conj_ofReal] at hlow
  exact Complex.ofReal_injective (mul_right_cancel₀ hw' (sub_eq_zero.mp hlow))

/-- Rayleigh bounds on any invariant part of the finite filtration. -/
private theorem bounds {P : Submodule ℂ (core N)} [FiniteDimensional ℂ P] {G : ℝ}
    (hG : 0 < G) {m n : ℕ} (hi : ∀ p ∈ P, K G p ∈ P)
    (hp : P ≤ room N n)
    (hm : ∀ p ∈ P, ∀ w : Word N, w.length < m → ⟪p,basisWord w⟫_ℂ = 0)
    (q : core N) (hq : q ∈ P) :
    (G/8*m) * ‖q‖^2 ≤ (⟪q,K G q⟫_ℂ).re ∧
    (⟪q,K G q⟫_ℂ).re ≤ (G/8*n*(n+(2:ℝ))) * ‖q‖^2 := by
  refine finite_rayleigh (K_symmetric G) P hi ?_ hq
  intro p h hh r he
  obtain ⟨w,hw,hw',he'⟩ := eigen_cost (show p.val ∈ F N n from hp h) hh he
  have hm' : m ≤ w.length := le_of_not_gt (fun h' => hw' (hm _ h w h'))
  rw [he']
  obtain ⟨h₁,h₂⟩ := cost_bounds hG w
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm') (by positivity)) h₁,
    h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) (by positivity))
      (add_le_add_left (Nat.cast_le.mpr hw) _) (by positivity) (by positivity))⟩

theorem high {G : ℝ} (hG : 0 < G) (m : ℕ) (p : core N) (hp : p.val ∈ (F N m)ᗮ) :
    G/8 * m * ‖p.val‖^2 ≤ (⟪p.val,(K G p).val⟫_ℂ).re := by
  obtain ⟨n,hn⟩ := (mem_core p.val).mp p.property
  let P := room N n ⊓ (room N m)ᗮ
  have hi : ∀ q ∈ P, K G q ∈ P := by
    intro q hq
    refine ⟨K_stable G q hq.1,?_⟩
    intro v hv
    rw [← K_symmetric G]
    exact hq.2 _ (K_stable G v hv)
  have hm : ∀ q ∈ P, ∀ w : Word N, w.length < m → ⟪q,basisWord w⟫_ℂ = 0 :=
    fun q hq w hw => inner_eq_zero_symm.mpr (hq.2 _ (basisWord_mem w hw.le))
  have h0 : p ∈ P := ⟨hn,fun _ hv => hp _ hv⟩
  exact (bounds hG hi (show P ≤ room N n from inf_le_left) hm p h0).1

theorem upper {G : ℝ} (hG : 0 < G) {n : ℕ} (p : core N) (hp : p.val ∈ F N n) :
    (⟪p,K G p⟫_ℂ).re ≤ G/8 * n * (n+(2:ℝ)) * ‖p‖^2 :=
  (bounds (m := 0) hG (P := room N n) (fun q hq => K_stable G q hq) le_rfl
    (by intros; omega) p hp).2

theorem diff_le {n : ℕ} (p : core N) (hp : p.val ∈ F N n) (e : Link N) (j : Fin 3) :
    ‖derivative e j p‖ ≤ (1 + (n:ℝ)) * ‖p‖ := by
  have h := (derivative_bound zero_lt_one e j p).trans (upper zero_lt_one p hp)
  have h2 : (n:ℝ) * (n+2) ≤ (1+n)^2 := by linarith
  have hn := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖p‖)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  nlinarith [mul_nonneg (sq_nonneg (1+(n:ℝ))) (sq_nonneg ‖p‖)]

end KS.Hamiltonian.Poly
