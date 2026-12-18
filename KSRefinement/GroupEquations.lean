import KSRefinement.AliasGroups
import KSRefinement.RealMomentum

/-!
# Restriction of the constrained equations to an intermediate alias

The multiplier acquires two inverse powers of the intermediate ratio,
and the scalar gauge coefficient acquires one. Consequently the
restricted solution is exactly the gauge-fixed lift of its own average.
-/

noncomputable section
namespace KS.Grouping
open Fiber Finset Real Tent
open scoped ComplexConjugate

variable {P K : ℕ} {θ : Momentum} {c : ℝ}

def group (m : Alias K) (X : Links (P*K)) : Links P := eu fun e => X (join m e.1,e.2)

@[simp] theorem group_apply (m : Alias K) (X : Links (P*K)) (l : Alias P) (i : Dir) :
    group m X (l,i) = X (join m l,i) := rfl

def field (θ : Momentum) (X : Links (P*K)) (m : Alias K) :=
  L P (middle θ m) (group m X)

def localMultiplier (θ : Momentum) (m : Alias K) (w : Vector) : Vector :=
  eu fun i => conj (link K (shifted θ m) i) * w i / (K:ℂ)^2

def localGauge (θ : Momentum) (m : Alias K) (t : ℂ) :=
  (vertex K (shifted θ m):ℂ) * t / K

theorem hessian_entry (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (c : ℝ) (X : Links (P*K)) (i : Dir) :
    Slab.hessian (P*K) c θ X (join m l,i) =
    (K:ℂ)^2 * Slab.hessian P c (middle θ m) (group m X) (l,i) := by
  simp only [Slab.hessian,weighted,fromFaces,ContinuousLinearMap.comp_apply,reverse_apply,
    faceMap_apply,rotate_apply,weight_join hP hK,q_join hP hK,map_mul,map_natCast,group_apply,
    mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem divergence_entry (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (X : Links (P*K)) :
    divergence (P*K) θ X (join m l) =
    (K:ℂ) * divergence P (middle θ m) (group m X) l := by
  simp only [divergence_apply,q_join hP hK,map_mul,map_natCast,group_apply,mul_sum,mul_assoc]

theorem local_equation (hP : 0 < P) (hK : 0 < K) (m : Alias K)
    {X : Links (P*K)} {w : Vector} (he : Slab.hessian (P*K) c θ X + Lstar (P*K) θ w = 0) :
    Slab.hessian P c (middle θ m) (group m X) +
      Lstar P (middle θ m) (localMultiplier θ m w) = 0 := by
  have hk : (K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  apply PiLp.ext
  rintro ⟨l,i⟩
  have hh := congrArg (fun v : Links (P*K) => v (join m l,i)) he
  simp only [PiLp.add_apply,Lstar_apply,PiLp.zero_apply,hessian_entry hP hK,link_join hP hK,
    map_mul] at hh
  simp only [PiLp.add_apply,Lstar_apply,PiLp.zero_apply,localMultiplier,eu_apply]
  field_simp
  linear_combination hh

theorem local_gauge (hP : 0 < P) (hK : 0 < K) (m : Alias K)
    {X : Links (P*K)} {t : ℂ} (hd : divergence (P*K) θ X = Mstar (P*K) θ t) :
    divergence P (middle θ m) (group m X) =
      Mstar P (middle θ m) (localGauge θ m t) := by
  have hk : (K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  apply PiLp.ext
  intro l
  have hh := congrArg (fun v : Scalar (P*K) => v (join m l)) hd
  simp only [divergence_entry hP hK,Mstar_apply,vertex_join hP hK,Complex.ofReal_mul] at hh
  rw [Mstar_apply,localGauge]
  simp only [divergence_apply,group_apply] at hh ⊢
  field_simp
  linear_combination hh

theorem nested (hc : 0 < c) (hP : 0 < P) (hK : 0 < K)
    (hθ : ∀ i, |θ i| ≤ π) (v : Vector) (m : Alias K) :
    let X := Slab.lift hc (mul_pos hP hK) hθ v
    Strip.lift P c (Strip.center (middle θ m)) (field θ X m) = group m X := by
  obtain ⟨he,_,hd⟩ := Slab.constraints hc (mul_pos hP hK) hθ v
  rw [P_apply,sub_eq_zero] at hd
  exact Strip.identified hc hP (local_equation hP hK m he) (local_gauge hP hK m hd)

theorem reconstruct (hc : 0 < c) (hP : 0 < P) (hK : 0 < K)
    (hθ : ∀ i, |θ i| ≤ π) (v : Vector) (x : Cover.Site) (i : Dir) :
    Strip.reconstruct (P*K) c x i v (Strip.center θ) = ∑ m : Alias K,
      Strip.reconstruct P c x i (field θ (Slab.lift hc (mul_pos hP hK) hθ v) m)
        (Strip.center (middle θ m)) := by
  rw [Strip.reconstruct,Strip.lift_real hc (mul_pos hP hK) hθ,sum_join]
  apply sum_congr rfl
  intro m _
  rw [Strip.reconstruct,nested hc hP hK hθ]
  simp only [group_apply,plane_join hP hK]

end KS.Grouping
