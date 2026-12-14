import KSRefinement.QuaternionLog
import KSRefinement.AxialReach

/-!
# Uniform derivative estimates for rooted coordinate monomials

The color coordinates use the genuine local logarithm with its smooth
equivariant extension. No small-field restriction occurs in the derivative
or support estimates. The same formula is used on a periodic lift.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover Finset

def χ (z : Site) (U : Links) (e : Edge) : Q := logQ (loop z U e)
def color (z : Site) (e : Component) (U : Links) := component e.2 (loop z U e.1)

theorem χ_gauge (z : Site) (g : Frame) (U : Links) (e : Edge) :
    χ z (gauge g U) e = adj (g z) (χ z U e) := by
  rw [χ,χ,loop_gauge]
  have he : ((g z * loop z U e * (g z)⁻¹ : SU2) : Q) = adj (g z) (loop z U e) := by
    simp only [adj,Submonoid.coe_mul,unitary.coe_inv]
  rw [he,logQ_equivariant]

@[simp] theorem χ_tree {e : Edge} (h : onTree e) (z : Site) (U : Links) : χ z U e = 0 := by
  rw [χ,tree_identity h]
  exact logQ_one

theorem color_tree {e : Component} (h : onTree e.1) (z : Site) (U : Links) :
    color z e U = 0 := by
  rw [color,tree_identity h]
  exact component_one _

theorem color_reach (z : Site) (e : Component) :
    Within z (radius e+1) (color z e) :=
  (loop_reach z e.1).comp fun q => component e.2 q

theorem color_uniform (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z e, Jet n (color z e) B
      (((n:ℝ)+1) * (6 * (1+(radius e:ℝ)))) := by
  choose b hb h using fun i => Jet.smooth n (component i) (component_smooth i n)
    (isCompact_closedBall (0:Q) 1)
  have h₀ (i) := zero_le_one.trans (hb i)
  have he (i) := single_le_sum (fun j _ => h₀ j) (mem_univ i)
  refine ⟨∑ i, b i,(hb 0).trans (he 0),fun z e => ?_⟩
  have hr (U : Links) : (loop z U e.1 : Q) ∈ Metric.closedBall (0:Q) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,unit_norm]
  exact (h e.2 _ _ (by positivity) (loop_length n z e.1) hr).mono (by positivity)
    (he _) le_rfl

variable {k : ℕ}

abbrev Tuple (k : ℕ) := Fin k → Component
def rangeOf (x : Tuple k) := Rooted.radius radius x
def monomial (z : Site) (x : Tuple k) (U : Links) := ∏ i, color z (x i) U

theorem monomial_reach (z : Site) (x : Tuple k) :
    Within z (rangeOf x+1) (monomial z x) := by
  intro U V h
  exact prod_congr rfl fun i _ =>
    (color_reach z (x i)).mono (Nat.add_le_add_right (Rooted.le_radius radius x i) 1) U V h

theorem monomial_tree (z : Site) (x : Tuple k) (U : Links) (i : Fin k)
    (h : onTree (x i).1) : monomial z x U = 0 :=
  prod_eq_zero (mem_univ i) (color_tree h z U)

theorem Jet.prod {T : Type} (s : Finset T) (f : T → Links → ℝ) (n : ℕ) (A a : ℝ)
    (h : ∀ i ∈ s, Jet n (f i) A a) :
    Jet n (fun U => ∏ i ∈ s, f i U) (A^s.card) (s.card*a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty,card_empty,pow_zero,Nat.cast_zero,zero_mul,norm_one] using
      Jet.const (1:ℝ) n
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_not_mem hi,pow_succ',Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((s.card:ℝ)*a)]
    exact (h i (mem_insert_self _ _)).mul
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

def factor (n k : ℕ) : ℝ := (k:ℝ) * ((n+1:ℝ) * 6)

theorem monomial_uniform (n k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z (x : Tuple k),
      Jet n (monomial z x) C (factor n k * (1+(rangeOf x:ℝ))) := by
  obtain ⟨B,hb,h⟩ := color_uniform n
  refine ⟨B^k,one_le_pow₀ hb,fun z x => ?_⟩
  have he (i : Fin k) (_ : i ∈ univ) : Jet n (color z (x i)) B
      (((n:ℝ)+1)*(6*(1+(rangeOf x:ℝ)))) := by
    refine (h z (x i)).mono (by positivity) le_rfl ?_
    have hi : (radius (x i):ℝ) ≤ rangeOf x := Nat.cast_le.mpr (Rooted.le_radius _ _ _)
    gcongr
  have g := Jet.prod univ (fun i => color z (x i)) _ _ _ he
  rw [card_univ,Fintype.card_fin] at g
  unfold factor
  simp only [mul_assoc]
  exact g

end KS.Axial
