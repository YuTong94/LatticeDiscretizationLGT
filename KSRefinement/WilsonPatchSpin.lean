import KSRefinement.WilsonLinearization
import KSRefinement.ReconstructionColor

/-!
# Half-turn symmetry of the Wilson log rate

Conjugation acts on both endpoint divergences, the flux and
the ambient differential of the logarithm. In each output color,
a half turn about a different axis negates the entire function.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (a b : Arm) (i : Fin 2) (o : Component) (p : Patch)
open Axial
variable (g : SU2) (d : Fin 3)

def spin (g : SU2) : Patch →L[ℝ] Patch :=
  ContinuousLinearMap.pi fun s =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) s.2).comp
      (transportCL g)).comp (atLink s.1.1 s.1.2.1 s.1.2.2)

theorem at_spin : atLink a b i (spin g p) = transportCL g (atLink a b i p) := rfl

theorem div_spin : div a (spin g p) = transportCL g (div a p) := by
  simp only [div,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,at_spin,map_add,map_sub]

theorem adj_eq (q : Quat) : adj g q = carry g q := by
  rw [adj,← unitary.coe_inv]
  rfl

theorem link_spin : link a b i (spin g p) = carry g (link a b i p) := by
  rw [link,at_spin]
  change (Cube.rotate (Cube.transport g _) : Quat) = _
  rw [rotate_transport]
  rfl

theorem imag_carry (q : Quat) : imag (carry g q) = carry g (imag q) := carry_im ..

theorem curl_spin : curl b (spin g p) = carry g (curl b p) := by
  simp only [curl,link_spin,← carry_mul,carry_star,imag_carry]

theorem prev_spin : prev i (spin g p) = carry g (prev i p) := by
  simp only [prev,link_spin,curl_spin,carry_mul,carry_star]

theorem speed_spin : speed i (spin g p) = carry g (speed i p) := by
  simp only [speed,curl_spin,prev_spin]
  split <;> rw [carry_sub]

theorem embed_spin (v : Color) : embed (transportCL g v) = carry g (embed v) :=
  (embed_transport _ _).trans (adj_eq _ _)

theorem total_spin : total i (spin g p) = carry g (total i p) := by
  simp only [total,speed_spin,div_spin,embed_spin,link_spin,carry_add,carry_mul,carry_sub]

theorem half_component (c : Fin 3) (hd : c ≠ d) (q : Quat) :
    Flat.componentL c (carry (halfSpin d) q) = -Flat.componentL c q := by
  simp only [Flat.componentL_eq,tangentCoord,carry,halfSpin]
  fin_cases d <;> fin_cases c <;>
    norm_num [Hamiltonian.axisQ,Quaternion.inner_def,Quaternion.mul_re,
      Quaternion.mul_imI,Quaternion.mul_imJ,Quaternion.mul_imK] at hd ⊢

theorem component_half (c : Fin 3) (hd : c ≠ d) (q : Quat) :
    Axial.component c (carry (halfSpin d) q) = -Axial.component c q := by
  change Flat.componentL c (logQ (carry (halfSpin d) q)) = -Flat.componentL c (logQ q)
  rw [← adj_eq,logQ_equivariant,adj_eq,half_component _ _ hd]

def carryL (g : SU2) : Quat →L[ℝ] Quat :=
  LinearMap.toContinuousLinearMap
    { toFun := carry g
      map_add' := carry_add g
      map_smul' := carry_smul g }

theorem component_rate (c : Fin 3) (hd : c ≠ d) (q w : Quat) :
    fderiv ℝ (Axial.component c) (carry (halfSpin d) q) (carry (halfSpin d) w) =
      -fderiv ℝ (Axial.component c) q w := by
  have hf := (component_smooth c 1).differentiable (by simp)
  have h : Axial.component c ∘ carryL (halfSpin d) = -Axial.component c :=
    funext (component_half d c hd)
  have hh := ((hf _).hasFDerivAt.comp q (carryL (halfSpin d)).hasFDerivAt)
  rw [h] at hh
  exact DFunLike.congr_fun (hh.unique (hf q).hasFDerivAt.neg) w

theorem law_half (hd : o.2 ≠ d) : law o (spin (halfSpin d) p) = -law o p := by
  rw [law,link_spin,total_spin,component_rate _ _ hd]
  rfl

end KS.SpatialFlow.Local
