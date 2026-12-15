import KSRefinement.CovariantCommute

/-!
# Cancellation of the two inverse-mesh terms in the Laplacian commutator
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (U : Config N) (i j : Fin 2) (X Y : Section N) (x : Vertex N)
  {A B C K L J W : ℝ}

def crossLine (X : Section N) :=
  -minus U j (cross U i j X) - down U j (cross U i j (minus U j X))

def crossLap (X : Section N) :=
  crossLine U i 0 X + crossLine U i 1 X

theorem crossLine_eq : crossLine U i j X =
    (N:ℝ) • (cross U i j X - down U j (cross U i j (down U j X))) := by
  rw [crossLine,minus_eq,minus_eq,cross_smul,cross_sub,map_smul,map_sub,smul_sub,
    smul_sub,smul_sub]
  abel

theorem plus_line : (N:ℝ)^2 • (plus U i (line U j X) - line U j (plus U i X)) =
    crossLine U i j X := by
  have h₁ :
      plus U i (line U j X) - line U j (plus U i X) =
        (N:ℝ)⁻¹ • (cross U i j X - down U j (cross U i j (down U j X))) := by
    rw [line_eq,line_eq,map_add,map_sub,map_sub,plus_up,plus_down,smul_sub]
    abel
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [h₁,crossLine_eq,smul_smul,sq,mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem plus_lap :
    plus U i (lap U X) = lap U (plus U i X) + crossLap U i X := by
  rw [lap_eq,lap_eq,map_smul,map_add,crossLap,← plus_line,← plus_line,
    smul_add,smul_add,smul_sub,smul_sub]
  abel

end KS.WilsonHeat
