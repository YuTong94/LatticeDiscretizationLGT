import KSRefinement.CasimirPower

/-!
# Radial polynomial tests of one link

An affine expression in the normalized trace supplies both the
displacement moments and the polynomial trial function for the trace.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Single
open Energy Wilson Function
open scoped RealInnerProductSpace

def affine (a b : ℝ) : C(SU2,ℂ) :=
  ⟨fun u => ((a + b*normalizedTrace u : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
      (Quaternion.continuous_re.comp continuous_subtype_val)))⟩

def radial (a b : ℝ) (n : ℕ) := (affine a b)^n

variable {N : ℕ} (a b : ℝ)

theorem affine_eval (u : SU2) : affine a b u = ((a + b*normalizedTrace u : ℝ) : ℂ) := rfl

theorem radial_eval (n : ℕ) (u : SU2) :
    radial a b n u = (((a+b*normalizedTrace u)^n:ℝ):ℂ) := by
  rw [radial,ContinuousMap.pow_apply,affine_eval,Complex.ofReal_pow]

theorem affine_link (e : Link N) :
    (fun U : Config N => affine a b (U e.1 e.2)) =
      (fun _ => (a:ℂ)) + (b:ℂ) • X (e,unitVec 0) := by
  funext U
  simp only [affine_eval,normalizedTrace,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,← (coordinates e U).1,coord]

theorem affine_mem (e : Link N) :
    (fun U : Config N => affine a b (U e.1 e.2)) ∈ space N 1 := by
  rw [affine_link]
  exact (space N 1).add_mem (const_mem _ _) ((space N 1).smul_mem _ (X_mem _))

theorem radial_link (e : Link N) (n : ℕ) :
    (fun U : Config N => radial a b n (U e.1 e.2)) ∈ space N n := by
  have h := pow_mem (affine_mem a b e) n
  simp only [mul_one] at h
  simpa only [radial,ContinuousMap.pow_apply,Pi.pow_def] using h

theorem radial_good (n : ℕ) : Good (radial a b n) := ⟨_,radial_link a b distinguished n⟩

theorem affine_C (e : Link N) (U : Config N) :
    casimir e (fun V => affine a b (V e.1 e.2)) U =
      ((3/4*b*normalizedTrace (U e.1 e.2):ℝ):ℂ) := by
  rw [affine_link,casimir_add (const_mem 0 _) ((space N 1).smul_mem _ (X_mem _)),
    casimir_const,zero_add,casimir_smul (X_mem _),casimir_X,if_pos rfl]
  have hx : X (e,unitVec 0) U = (normalizedTrace (U e.1 e.2) : ℂ) := (coordinates e U).1
  simp only [Pi.smul_apply,smul_eq_mul,hx]
  push_cast
  ring

theorem affine_pair (e : Link N) (U : Config N) :
    pair e (fun V => affine a b (V e.1 e.2)) (fun V => affine a b (V e.1 e.2)) U =
      ((b^2/4*(1-normalizedTrace (U e.1 e.2)^2):ℝ):ℂ) := by
  let l : Letter N := (e,unitVec 0)
  have he : pair e (fun V => affine a b (V e.1 e.2)) (fun V => affine a b (V e.1 e.2)) U =
      (b:ℂ)^2 * pair e (X l) (X l) U := by
    have hd (j : Fin 3) : D e j (fun V => affine a b (V e.1 e.2)) = (b:ℂ) • D e j (X l) := by
      rw [affine_link,(Diff.const _).add_rule ((diff_X _).smul _),D_const,zero_add,
        (diff_X _).scale]
    simp only [pair,hd,Finset.sum_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hu : ⟪l.2,l.2⟫ = 1 := by
    norm_num [l,unitVec,Quaternion.inner_def,Quaternion.mul_re]
  rw [he,pair_X,if_pos ⟨rfl,rfl⟩,hu]
  have hx : X l U = (normalizedTrace (U e.1 e.2) : ℂ) := (coordinates e U).1
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,hx]
  push_cast
  ring

end KS.Hamiltonian.Poly.Single
