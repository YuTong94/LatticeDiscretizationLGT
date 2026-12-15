import KSRefinement.TrackDirectionDecay

/-!
# Finite algebra of local site functions
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}

theorem decay_one (hr : 0 ≤ R) (hη : 0 < η) : exp (-η*R) ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) hr)

namespace Local

theorem const (c : ℝ) : Local (fun _ _ _ _ => c) := by
  constructor
  · intro r _ n
    exact ⟨max 1 |c|,le_max_left ..,fun _ _ _ _ _ => AtBound.const (by
      rw [Real.norm_eq_abs]; exact le_max_right ..)⟩
  intro r _
  exact ⟨1,1,zero_lt_one,le_rfl,by
    intro N M _ _ x y p q R _ _ _ _ _
    simp only [sub_self,abs_zero,one_mul]
    exact (exp_pos _).le⟩

theorem add (h : Local F) (g : Local G) :
    Local (fun N _ x p => F N x p + G N x p) := by
  constructor
  · intro r hr n
    obtain ⟨A,ha,ha'⟩ := h.jets hr n
    obtain ⟨B,hb,hb'⟩ := g.jets hr n
    exact ⟨A+B,by linarith,fun _ _ _ hp x => (ha' hp x).add (hb' hp x)⟩
  intro r hr
  obtain ⟨η,A,hη,ha,ha'⟩ := h.values hr
  obtain ⟨θ,B,hθ,hb,hb'⟩ := g.values hr
  refine ⟨min η θ,A+B,lt_min hη hθ,by linarith,?_⟩
  intro N M _ _ x y p q R hp hq hR hf hm
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans
    (add_le_add (ha'.relax le_rfl (zero_le_one.trans ha) (min_le_left ..) hp hq hR hf hm)
      (hb'.relax le_rfl (zero_le_one.trans hb) (min_le_right ..) hp hq hR hf hm))

theorem mul (h : Local F) (g : Local G) :
    Local (fun N _ x p => F N x p * G N x p) := by
  constructor
  · intro r hr n
    obtain ⟨A,ha,ha'⟩ := h.jets hr n
    obtain ⟨B,hb,hb'⟩ := g.jets hr n
    exact ⟨2^n*A*B,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ha) hb,
      fun _ _ _ hp x => (ha' hp x).mul (hb' hp x)⟩
  intro r hr
  obtain ⟨η,A,hη,ha,hj,ha'⟩ := h.common hr 0
  obtain ⟨θ,B,hθ,hb,hk,hb'⟩ := g.common hr 0
  have h₀ := zero_le_one.trans ha
  have h₁ := zero_le_one.trans hb
  refine ⟨min η θ,2*(A*B),lt_min hη hθ,
    one_le_mul_of_one_le_of_one_le one_le_two (one_le_mul_of_one_le_of_one_le ha hb),?_⟩
  intro N M _ _ x y p q R hp hq hR hf hm
  have hv₁ : |F N x p| ≤ A := (hj hp x).value
  have hv₂ : |G M y q| ≤ B := (hk hq y).value
  have hu₁ := ha'.relax le_rfl h₀ (min_le_left η θ) hp hq hR hf hm
  have hu₂ := hb'.relax le_rfl h₁ (min_le_right η θ) hp hq hR hf hm
  rw [show F N x p * G N x p - F M y q * G M y q =
    F N x p * (G N x p - G M y q) + (F N x p - F M y q) * G M y q by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hv₁ hu₂ (abs_nonneg _) h₀)
    (mul_le_mul hu₁ hv₂ (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem sum {I : Type} {s : Finset I} {f : I → SiteFn} (h : ∀ i ∈ s, Local (f i)) :
    Local (fun N _ x p => ∑ i ∈ s, f i N x p) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Local
end KS.Microscopic.Path
