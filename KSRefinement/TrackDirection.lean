import KSRefinement.TrackGenerators

/-!
# Splitting the ray derivative into physical clock and spatial directions
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}
open Hamiltonian
variable {i : Link N × Fin 3}

theorem recover_coord (v : Quat) (hv : v.re = 0) :
    ∑ j, Axial.tangentCoord j v • Axial.gen j = v := by
  ext <;> simp [Fin.sum_univ_three,Axial.gen,Axial.tangentCoord,axisQ,Quaternion.inner_def,
    Quaternion.mul_re,hv] <;> ring

theorem tangent_decomposition (q : SU2) (v : Quat) (ht : ⟪(q:Quat),v⟫ = 0) :
    ∑ j, Axial.tangentCoord j (v * star (q:Quat)) • (Axial.gen j * q) = v := by
  have hr : (v * star (q:Quat)).re = 0 := by
    rw [← Quaternion.inner_def,real_inner_comm]; exact ht
  simp only [← smul_mul_assoc,← Finset.sum_mul]
  rw [recover_coord _ hr,mul_assoc,show star (q:Quat) * (q:Quat) = 1 from q.property.1,mul_one]

theorem Within.momentum_basis (h : Within (inputs U W s)) :
    ∑ e : Link N, ∑ j : Fin 3, drive (inputs U W s) (e,j) • basis (base W) e j =
      momentum (inputs U W s) := by
  funext l
  rw [Finset.sum_apply,Finset.sum_eq_single l]
  · simp only [Finset.sum_apply,Pi.smul_apply,basis,if_true,drive]
    exact tangent_decomposition (W l.1 l.2) _ (h.terminal_tangent l)
  · intro e _ he
    simp [Finset.sum_apply,basis,Ne.symm he]
  simp

def endpointVec : Frame N →L[ℝ] Data N :=
  (ContinuousLinearMap.inr ℝ (Frame N) (Frame N × ℝ)).comp
    (ContinuousLinearMap.inl ℝ (Frame N) ℝ)

theorem Within.ray_decomposition (h : Within (inputs U W s)) :
    raySpeed (inputs U W s) 1 =
      s • ((0,0,1) : Data N) + ∑ e : Link N, ∑ j : Fin 3,
        drive (inputs U W s) (e,j) • direction (e,j) (inputs U W s) := by
  have he := congrArg endpointVec h.momentum_basis
  simp only [map_sum,map_smul] at he
  change _ = _ + ∑ e : Link N, ∑ j : Fin 3, drive (inputs U W s) (e,j) •
    endpointVec (basis (base W) e j)
  rw [he,raySpeed_at]
  change (0,momentum (inputs U W s),s) =
    s • ((0,0,1) : Data N) + (0,momentum (inputs U W s),0)
  simp

theorem Within.ray_eq (h : Within (inputs U W s)) (H : Data N → ℝ) :
    rayDerivative H (inputs U W s) = s * clockD H (inputs U W s) +
      ∑ e : Link N, ∑ j : Fin 3, drive (inputs U W s) (e,j) * leftD (e,j) H (inputs U W s) := by
  simp only [rayDerivative,h.ray_decomposition,map_add,map_sum,map_smul,smul_eq_mul,clockD,leftD]

theorem Good.transport (h : Good H) (hp : Safe (inputs U W s)) (hs : 0 < s) :
    clockD H (inputs U W s) + Microscopic.pairing (action U s) (fun y => H (inputs U y s)) W =
      rayDerivative H (inputs U W s) / s := by
  have he (e : Link N) (j : Fin 3) : Microscopic.diff e j (action U s) W =
      drive (inputs U W s) (e,j)/s := (hp.domain.action_diff e j).deriv
  simp only [hp.domain.ray_eq,Microscopic.pairing,he,h.left_eq hp,div_mul_eq_mul_div,
    ← Finset.sum_div,add_div,mul_div_cancel_left₀ _ hs.ne']

end KS.Microscopic.Path
