import KSRefinement.RootEnergy
import KSRefinement.SymmetricArray

/-!
# Rooted Gaussian arrays in the exponential coefficient norm

Use relative coordinates. The three color channels contribute an
identity matrix on each pair of links. Tree edges are removed before
putting the array into the weighted space of Taylor coefficients.
-/

noncomputable section
namespace KS.Cover

def onTree (e : Edge) : Prop :=
  e.2 = 2 ∨ (e.2 = 1 ∧ e.1 2 = 0) ∨ (e.2 = 0 ∧ e.1 1 = 0 ∧ e.1 2 = 0)

theorem onTree_zero (A : Field) {e : Edge} (h : onTree e) : tree A e = 0 := by
  rcases e with ⟨x,i⟩
  rcases h with h|⟨h,hz⟩|⟨h,hy,hz⟩
  · change i = 2 at h
    rw [h,← point_eta x,tree2]
  · change i = 1 at h
    change x 2 = 0 at hz
    rw [h,← point_eta x,tree1,hz,line_zero,neg_zero]
  change i = 0 at h
  change x 1 = 0 at hy
  change x 2 = 0 at hz
  rw [h,← point_eta x,tree0,hy,hz,line_zero,line_zero,neg_zero,sub_zero]

end KS.Cover

namespace KS.SlabTime
open Finset Real Rooted
open Cover (Site Edge Component onTree)
open scoped Classical

abbrev List₂ := Fin 2 → Component
abbrev Matrix₂ := Edge → Edge → ℝ

def live (a b : Component) := ¬onTree a.1 ∧ ¬onTree b.1 ∧ a.2 = b.2

def scalar (F : Matrix₂) (a b : Component) : ℝ :=
  if live a b then F a.1 b.1 else 0

def encode (μ : ℝ) (F : Matrix₂) (x : List₂) :=
  Rooted.weight μ (radius Cover.radius) x * scalar F (x 0) (x 1)

def cost (C δ : ℝ) := C * (Cover.volume δ * 3)^2

theorem cost_nonneg {C : ℝ} (hC : 0 ≤ C) (δ : ℝ) : 0 ≤ cost C δ :=
  mul_nonneg hC (sq_nonneg _)

theorem cost_mul (C a δ : ℝ) : cost (C*a) δ = cost C δ * a := by unfold cost; ring

theorem scalar_comm {F : Matrix₂} (h : ∀ a b, F a b = F b a) (a b : Component) :
    scalar F a b = scalar F b a := by
  rw [scalar,scalar,h a.1 b.1,show live a b ↔ live b a by unfold live; exact
    ⟨fun ⟨ha,hb,he⟩ => ⟨hb,ha,he.symm⟩,fun ⟨ha,hb,he⟩ => ⟨hb,ha,he.symm⟩⟩]

theorem encode_sub (μ : ℝ) (F G : Matrix₂) (x : List₂) :
    encode μ F x - encode μ G x = encode μ (F-G) x := by
  by_cases h : live (x 0) (x 1) <;> simp [encode,scalar,h,mul_sub]

theorem encode_symm {F : Matrix₂} (h : ∀ a b, F a b = F b a)
    (μ : ℝ) (σ : Equiv.Perm (Fin 2)) (x : List₂) : encode μ F (x ∘ σ) = encode μ F x := by
  have hn : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  simp only [encode,Rooted.weight,radius_perm,Function.comp_apply]
  have he : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂,scalar_comm h (x 1)]

set_option maxHeartbeats 800000 in
theorem component_mass {δ : ℝ} (hd : 0 < δ) :
    Mass (fun a : Component => exp (-δ * Cover.radius a)) (Cover.volume δ * 3) := by
  have hh : HasSum (fun _ : Fin 3 => (1:ℝ)) 3 := by
    simpa using hasSum_fintype (fun _ : Fin 3 => (1:ℝ))
  have hv : HasSum (fun e : Edge => exp (-δ * Cover.edgeRadius e)) (Cover.volume δ) :=
    (Cover.summable_volume hd).hasSum
  have ht := hv.mul hh (summable_mul_of_summable_norm hv.summable.norm hh.summable.norm)
  change HasSum (fun a : Component => exp (-δ * Cover.radius a) * 1) _ at ht
  simp only [mul_one] at ht
  exact ⟨fun _ => (exp_pos _).le,ht.summable,ht.tsum_eq.le⟩

theorem encode_mass {F : Matrix₂} {α μ C : ℝ} (hμ : 0 ≤ μ) (hg : μ < α) (hc : 0 ≤ C)
    (hF : ∀ a b, |F a b| ≤ C * exp (-α * (Cover.edgeRadius a + (Cover.edgeRadius b:ℝ)))) :
    Mass (fun x => |encode μ F x|) (cost C (α-μ)) := by
  have hh := Mass.product (k := 2) (F := fun _ a => exp (-(α-μ) * Cover.radius a))
    (a := fun _ => Cover.volume (α-μ)*3) (fun _ => component_mass (sub_pos.mpr hg))
  rw [Fin.prod_univ_two,← sq] at hh
  refine (hh.scale hc).smaller (fun _ => abs_nonneg _) ?_
  intro x
  have hr : (radius Cover.radius x:ℝ) ≤ Cover.radius (x 0) + (Cover.radius (x 1):ℝ) := by
    norm_cast
    apply Finset.sup_le_iff.mpr
    intro i _
    fin_cases i
    · exact Nat.le_add_right _ _
    exact Nat.le_add_left _ _
  rw [encode,abs_mul,Rooted.weight,abs_of_pos (exp_pos _),tensor,Fin.prod_univ_two,← exp_add]
  by_cases h : live (x 0) (x 1)
  · rw [scalar,ite_eq_left h]
    refine (mul_le_mul_of_nonneg_left (hF _ _) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [exp_le_exp]
    change _ + -α * ((Cover.radius (x 0):ℝ) + Cover.radius (x 1)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hr hμ]
  rw [scalar,ite_eq_right h,abs_zero,mul_zero]
  exact mul_nonneg hc (exp_pos _).le

end KS.SlabTime
