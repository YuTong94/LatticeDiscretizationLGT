import KSRefinement.RealTime.CommonGrid
import KSRefinement.RealTime.Limit
import KSRefinement.PaperTrace

/-!
# The physical trace, its equal-time specialization and the conditional rate
-/
noncomputable section
namespace KS.RealTime
open Filter Real Topology Wilson
open scoped InnerProductSpace
set_option synthInstance.maxSize 4096

variable {N m : ℕ} [NeZero N] (p : PhysicalParameters N) (γ : Fin m → Rectangle)

/-- The prescribed Heisenberg product in the two independently chosen trace bases. -/
def timeTrace (n : ℕ) (b d : Basis p.model n) (t : Fin m → ℝ) :=
  thermal p.model γ n (orderedList t) b d

/-- Basis-free matrix coefficient representing the physical trace. -/
def value (n : ℕ) (t : Fin m → ℝ) :=
  (physical p.model γ n).correlation (orderedList t)

theorem timeTrace_eq (n : ℕ) (b d : Basis p.model n) :
    timeTrace p γ n b d = value p γ n :=
  funext fun _ => thermal_eq _ _ _ _ _ _

theorem value_continuous (n : ℕ) : Continuous (value p γ n) :=
  (physical p.model γ n).continuous_correlation

theorem value_unit (n : ℕ) (t : Fin m → ℝ) : ‖value p γ n t‖ ≤ 1 := by
  let S := physical p.model γ n
  obtain ⟨⟨b⟩,_,Z,hZ,_,h⟩ := trace_exists p.model γ n []
  have hz : Z ≠ 0 := fun he => by simp [he] at hZ
  have h₀ : S.correlation [] = 1 := by
    rw [show S = physical p.model γ n from rfl,← thermal_eq _ _ _ _ b b,thermal]
    have he : numerator p.model γ n [] b = denominator p.model n b := by
      funext i
      simp [numerator,denominator]
    rw [he,(h b).2.tsum_eq,div_self hz]
  exact S.correlation_unit h₀ (orderedList t)

/-- The product at zero agrees with the existing equal-time result in every basis. -/
theorem at_zero (n : ℕ) (b d : Basis p.model n) :
    timeTrace p γ n b d 0 = Paper.thermal p ((List.finRange m).map γ) n b d := by
  have hu : (energy p.model n).U 0 = 1 := ContinuousLinearMap.ext fun x =>
    (energy p.model n).U_zero x
  have he : (orderedList (0 : Fin m → ℝ)).map (heisenberg p.model γ n) =
      ((List.finRange m).map γ).map (fun r => p.model.insertionOperator [r] n) := by
    simp [orderedList,List.map_map,Function.comp_def,heisenberg,hu]
  unfold timeTrace thermal numerator
  rw [he]
  rfl

theorem refines_of_increment {T : ℕ} [NeZero T] (R : p.Trajectory T)
    {K d u₀ : ℝ} (hk : 0 ≤ K) (hd : 0 < d) (hu₀ : 0 < u₀) (hu : u₀ ≤ 1)
    (hinc : TimeModulus p.model γ T K d u₀) :
    Refines N (value p γ) := by
  intro H hH
  obtain ⟨C,c,hC,hc,h⟩ := of_time_modulus R γ m hH hk hd hu₀ hu hinc
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [h] with n hn n' hn' t ht
  exact hn n' hn' _ (orderedList_length t) (orderedList_window ht)

theorem error_physical (C c : ℝ) (n : ℕ) :
    error N m C c n =
      C * exp (-c * (log^[1+m/2] (p.L / (p.a₀ / 2^n))) ^ (1/100000000000:ℝ)) := by
  rw [error,modulus,level_physical N n p.length_pos p.spacing_pos p.grid,Nat.add_comm 1,
    Function.iterate_succ_apply]
  rfl

end KS.RealTime
