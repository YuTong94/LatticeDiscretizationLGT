import KSRefinement.RadialGenerator

/-!
# Two one-sided radial estimates, including antipodal links
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Single
open Energy Wilson

theorem distance_energy (G : ℝ) (n : ℕ) (u : SU2) :
    -(component G (distancePower (n+1)) u).re =
      G * (n+1:ℝ) / 8 * (Axial.cost u)^n *
        (3*normalizedTrace u + (n:ℝ)*(1+normalizedTrace u)) := by
  cases n with
  | zero =>
    rw [distancePower,radial_first,Complex.ofReal_re]
    simp
    ring
  | succ n =>
    rw [distancePower,radial_energy,Complex.ofReal_re,Axial.cost,Nat.cast_succ]
    ring

theorem distance_le {G : ℝ} (hg : 0 < G) (n : ℕ) (u : SU2) :
    -(component G (distancePower (n+1)) u).re ≤ G * (n+1:ℝ)^2 * Axial.cost u ^ n := by
  rw [distance_energy]
  have hu := (abs_le.mp (abs_normalizedTrace_le_one u)).2
  have hc := Axial.cost_nonneg u
  have h : 3*normalizedTrace u + (n:ℝ)*(1+normalizedTrace u) ≤ 8 * (n+1:ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤
    G * (n+1:ℝ) / 8 * Axial.cost u^n)).trans_eq (by ring)

theorem peak_energy (G : ℝ) (n : ℕ) (u : SU2) :
    (component G (peak (n+2)) u).re =
      G * (n+2:ℝ) / 16 * (base u)^(n+1) * (3 - (n+4:ℝ)*Axial.cost u) := by
  rw [peak,radial_energy,Complex.ofReal_re,base,Axial.cost,
    show (1:ℝ)/2+1/2*normalizedTrace u = (1+normalizedTrace u)/2 by ring]
  ring

theorem peak_le {G : ℝ} (hg : 0 < G) {m : ℕ} (hm : 2 ≤ m) (u : SU2) :
    (component G (peak m) u).re ≤
      (3*G*m/16 - G*(m:ℝ)^2/16 * Axial.cost u) * (base u)^m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 2,peak_energy]
  have h₁ := base_nonneg u
  have h₂ := Axial.cost_nonneg u
  have h₃ : 3 - (n+4:ℝ)*Axial.cost u ≤ (3 - (n+2:ℝ)*Axial.cost u) * base u := by
    have h : 3 - (n+4:ℝ)*Axial.cost u + (Axial.cost u/2 + (n+2:ℝ)*Axial.cost u^2/2) =
        (3 - (n+2:ℝ)*Axial.cost u) * base u := by unfold Axial.cost base; ring
    exact (le_add_of_nonneg_right (by positivity)).trans_eq h
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤
    G * (n+2:ℝ) / 16 * (base u)^(n+1))).trans_eq ?_
  push_cast
  ring

end KS.Hamiltonian.Poly.Single
