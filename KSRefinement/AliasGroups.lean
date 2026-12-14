import KSRefinement.ConstantMode

/-!
# Grouping fine frequencies through an intermediate spacing

The fine-to-intermediate ratio is P and the intermediate-to-coarse
ratio is K. The low digit of a total alias is its intermediate alias.
-/

noncomputable section
namespace KS.Grouping
open Fiber Finset Real Tent
open scoped ComplexConjugate

variable {P K : ℕ} {θ : Momentum}

def join (m : Alias K) (l : Alias P) : Alias (P*K) := fun i => finProdFinEquiv (l i,m i)

theorem join_val (m : Alias K) (l : Alias P) (i : Dir) :
    ((join m l) i).val = (m i).val + K*(l i).val := finProdFinEquiv_apply_val _

def splitEquiv (P K : ℕ) : Alias K × Alias P ≃ Alias (P*K) where
  toFun a := join a.1 a.2
  invFun a := (fun i => (finProdFinEquiv.symm (a i)).2,fun i => (finProdFinEquiv.symm (a i)).1)
  left_inv a := by
    apply Prod.ext <;> funext i <;> simp [join]
  right_inv a := by
    funext i
    exact finProdFinEquiv.apply_symm_apply (a i)

theorem sum_join {A : Type} [AddCommMonoid A] (f : Alias (P*K) → A) :
    ∑ n, f n = ∑ m : Alias K, ∑ l : Alias P, f (join m l) := by
  rw [← Equiv.sum_comp (splitEquiv P K),Fintype.sum_prod_type]
  rfl

def middle (θ : Momentum) (m : Alias K) : Momentum := fun i => shifted θ m i / K

theorem shifted_join (hK : 0 < K) (θ : Momentum) (m : Alias K) (l : Alias P) (i : Dir) :
    shifted θ (join m l) i = K * shifted (middle θ m) l i := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  simp only [shifted,middle,join_val,Nat.cast_mul,Nat.cast_add]
  field_simp
  ring

theorem join_frequency (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (i : Dir) :
    shifted θ (join m l) i / ((P*K:ℕ):ℝ) = shifted (middle θ m) l i / P := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  rw [shifted_join hK,Nat.cast_mul]
  field_simp
  ring

theorem wave_join (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (i : Dir) :
    Strip.wave false (Strip.center θ) (join m l) i =
      Strip.wave false (Strip.center (middle θ m)) l i := by
  rw [Strip.wave_real,Strip.wave_real,join_frequency hP hK]

theorem plane_join (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (x : Cover.Site) :
    Strip.plane (Strip.center θ) (join m l) x =
      Strip.plane (Strip.center (middle θ m)) l x := by
  simp only [Strip.plane,wave_join hP hK]

theorem plane_middle (θ : Momentum) (m : Alias K) (x : Cover.Site) :
    Strip.plane (Strip.center θ) m x = Strip.character (Strip.center (middle θ m)) x := by
  simp only [Strip.plane,Strip.character,Strip.wave_real,middle,Strip.center,phase]

theorem q_join (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (i : Dir) :
    q θ (join m l) i = (K:ℂ) * q (middle θ m) l i := by
  rw [q,q,join_frequency hP hK,Nat.cast_mul,mul_comm (P:ℂ),mul_assoc]

theorem weight_join (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (c : ℝ) (i j : Dir) :
    Slab.faceWeight c θ (join m l,i,j) = Slab.faceWeight c (middle θ m) (l,i,j) := by
  simp only [Slab.faceWeight,Slab.spatial,Slab.temporal,Slab.phaseAt,join_frequency hP hK]

theorem phase_alias (x : ℝ) (j : ℕ) : phase (x + 2*π*j) = phase x := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨j,?_⟩
  push_cast
  ring

theorem phase_middle (hP : 0 < P) (θ : Momentum) (l : Alias P) (i : Dir) :
    phase (shifted θ l i / P) ^ P = phase (θ i) := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  rw [phase_pow,mul_div_cancel₀ _ hp.ne',shifted,phase_alias]

theorem geom_product (P K : ℕ) (x : ℂ) :
    ∑ j ∈ range (P*K), x^j = (∑ j ∈ range P, x^j) * ∑ j ∈ range K, (x^P)^j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => x^j),
    ← Fin.sum_univ_eq_sum_range (fun j => x^j),
    ← Fin.sum_univ_eq_sum_range (fun j => (x^P)^j)]
  let e : Fin K × Fin P ≃ Fin (P*K) := finProdFinEquiv.trans (finCongr (Nat.mul_comm K P))
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  simp [e,finProdFinEquiv_apply_val,pow_add,pow_mul]

theorem box_join (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (i : Dir) :
    box (P*K) (shifted θ (join m l) i) =
      box P (shifted (middle θ m) l i) * box K (shifted θ m i) := by
  rw [box,box,box,join_frequency hP hK,geom_product,phase_middle hP,Nat.cast_mul,
    div_mul_div_comm]
  rfl

theorem vertex_join (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K) (l : Alias P) :
    vertex (P*K) (shifted θ (join m l)) =
      vertex P (shifted (middle θ m) l) * vertex K (shifted θ m) := by
  simp only [vertex,tent,box_join hP hK,norm_mul,mul_pow,prod_mul_distrib]

theorem link_join (hP : 0 < P) (hK : 0 < K) (θ : Momentum) (m : Alias K)
    (l : Alias P) (i : Dir) :
    link (P*K) (shifted θ (join m l)) i =
      link P (shifted (middle θ m) l) i * link K (shifted θ m) i := by
  rw [link,link,link,vertex_join hP hK,box_join hP hK,Complex.ofReal_mul,mul_mul_mul_comm]

end KS.Grouping
