import KSRefinement.SurfaceAverage

/-!
# A normalized positive average over filling plaquettes
-/

noncomputable section
namespace KS.Block
open Fiber Finset
open Cover (Site)

variable {N : ℕ} {z : Site} {i j : Dir} {f g : Site → ℝ}

theorem surface_mono (h : ∀ x, f x ≤ g x) :
    surface N z i j f ≤ surface N z i j g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _) (by positivity)

theorem surface_const (hN : 0 < N) (z : Site) (i j : Dir) (b : ℝ) :
    surface N z i j (fun _ => b) = b := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  simp only [surface,sum_const,card_univ,Cover.child_card,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  field_simp
  ring

theorem surface_add (N : ℕ) (z : Site) (i j : Dir) (f g : Site → ℝ) :
    surface N z i j (fun x => f x + g x) = surface N z i j f + surface N z i j g := by
  simp only [surface,sum_add_distrib,add_div]

theorem surface_mul (N : ℕ) (z : Site) (i j : Dir) (a : ℝ) (f : Site → ℝ) :
    surface N z i j (fun x => a*f x) = a * surface N z i j f := by
  simp only [surface,← mul_sum,mul_div_assoc]

theorem surface_sq (hN : 0 < N) (z : Site) (i j : Dir) (f : Site → ℝ) :
    (surface N z i j f)^2 ≤ surface N z i j (fun x => f x ^ 2) := by
  let m := surface N z i j f
  have h : surface N z i j (fun x => 2*m * f x - m^2) ≤ surface N z i j (fun x => f x ^ 2) :=
    surface_mono fun x => by linarith only [sq_nonneg (f x - m)]
  rw [surface_sub,surface_mul,surface_const hN] at h
  change m^2 ≤ _
  exact le_trans (show m^2 ≤ 2*m*m-m^2 by linarith) h

theorem surface_le (hN : 0 < N) {D : ℝ}
    (h : ∀ v l k, (∑ u : Alias N, f (patch z i j u v k l)) ≤ D * (N:ℝ)^3) :
    surface N z i j f ≤ D := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [surface,div_le_iff₀ (by positivity),sum_comm]
  have h₁ (v : Alias N) :
      ∑ u : Alias N, ∑ l : Fin N, ∑ k : Fin N, f (patch z i j u v k l) ≤
        ∑ _l : Fin N, ∑ _k : Fin N, D * (N:ℝ)^3 := by
    rw [sum_comm]
    apply sum_le_sum
    intro l _
    rw [sum_comm]
    apply sum_le_sum
    exact fun k _ => h v l k
  refine (sum_le_sum fun v _ => h₁ v).trans_eq ?_
  simp only [sum_const,card_univ,Cover.child_card,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  ring

end KS.Block
