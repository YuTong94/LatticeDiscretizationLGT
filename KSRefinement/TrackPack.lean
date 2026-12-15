import KSRefinement.TrackSlabJets

/-!
# Packing the three real Maxwell signals into a quaternion track

The continuous linear embedding commutes with both time primitives.
The color metric contributes a factor of four when the kinetic
energy is expressed in the real signal coordinates.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {p : Data N} {e : Link N} {j : Fin 3} {n : ℕ}
  {F K : Data N → ℝ}
open Hamiltonian

open SlabTime (Curve)
abbrev Triple := Fin 3 → Curve

def bundle (a : Triple) : Track Cube.Color :=
  ⟨fun t i => a i t,continuous_pi fun i => (a i).continuous⟩

def encode : Triple →ₗ[ℝ] Track Quat where
  toFun a := ⟨fun t => Cube.embed (bundle a t),Cube.embed.continuous.comp (bundle a).continuous⟩
  map_add' a b := ContinuousMap.ext fun t => map_add Cube.embed (bundle a t) (bundle b t)
  map_smul' c a := ContinuousMap.ext fun t => map_smul Cube.embed c (bundle a t)

theorem encode_at (a : Triple) (t : Time) :
    encode a t = Cube.embed (fun i => a i t) := rfl

theorem encode_skew (a : Triple) : star (encode a) = -encode a :=
  ContinuousMap.ext fun _ => Cube.embed_skew _

theorem encode_flat (a : Cube.Color) :
    encode (fun i => SlabTime.constant (a i)) = flat (Cube.embed a) := rfl

theorem bundle_J (a : Triple) (t : Time) :
    bundle (fun i => SlabTime.J (a i)) t = J (bundle a) t := by
  funext i
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).intervalIntegral_comp_comm
    ((continuous_extend (bundle a)).intervalIntegrable 0 t.val)

theorem encode_J (a : Triple) :
    encode (fun i => SlabTime.J (a i)) = J (encode a) := by
  apply ContinuousMap.ext
  intro t
  change Cube.embed (bundle (fun i => SlabTime.J (a i)) t) = _
  rw [bundle_J]
  exact (Cube.embed.intervalIntegral_comp_comm
    ((continuous_extend (bundle a)).intervalIntegrable 0 t.val)).symm

theorem encode_mean (a : Triple) :
    Cube.embed (fun i => SlabTime.mean (a i)) = mean (encode a) :=
  DFunLike.congr_fun (encode_J a) 1

theorem encode_pin (a : Triple) :
    encode (fun i => SlabTime.pin (a i)) = pin (encode a) := by
  change encode ((fun i => SlabTime.J (a i)) -
    (fun i => SlabTime.constant (SlabTime.mean (SlabTime.J (a i))))) = _
  rw [map_sub,encode_flat,encode_mean,encode_J,pin_eq]

theorem encode_square (a : Triple) :
    (4:ℝ) • dot (encode a) (encode a) = ∑ i, a i * a i := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply,smul_eq_mul,dot_eq,real_inner_self_eq_norm_sq,encode_at,
    ← Cube.color_square,ContinuousMap.sum_apply]
  simp only [sq,ContinuousMap.mul_apply]

theorem encode_kinetic (a : Triple) :
    4 * mean (dot (encode a) (encode a)) = ∑ i, SlabTime.kinetic (a i) := by
  rw [← smul_eq_mul,← map_smul,encode_square,map_sum]
  rfl

end KS.Microscopic.Path
