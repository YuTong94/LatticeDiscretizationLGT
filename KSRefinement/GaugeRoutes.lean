import KSRefinement.GaugeBoundary

/-!
# From edge control to a boundary Lipschitz estimate

On one face take monotone paths through the coordinatewise minimum.
For two different faces insert a common vertex, unless they are opposite,
in which case the diameter bound suffices.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}

def length (x y : Site) := ∑ i, (y i - x i)

theorem length_nonneg (h : x ≤ y) : 0 ≤ length x y :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h i)

theorem length_step (x y : Site) (i : Fin 3) : length (step x i) y = length x y - 1 := by
  simp only [length,step,Pi.add_apply,← sub_sub,Finset.sum_sub_distrib,Pi.single_apply]
  simp

theorem length_le (h : x ≤ y) : (length x y : ℝ) ≤ 3 * dist x y := by
  have hb (i : Fin 3) : (y i : ℝ) - x i ≤ dist x y := by
    have he : (x i:ℝ) ≤ y i := by exact_mod_cast h i
    simpa only [Int.dist_eq,abs_sub_comm (x i:ℝ),abs_of_nonneg (sub_nonneg.mpr he)]
      using dist_le_pi_dist x y i
  rw [length,Int.cast_sum]
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show ((y i - x i:ℤ):ℝ) ≤ dist x y by rw [Int.cast_sub]; exact hb i)).trans_eq
  simp

def EdgeBound (f : Frame) (P : Set Site) (r : ℝ) : Prop :=
  ∀ x ∈ P, ∀ i, step x i ∈ P → dist (f x) (f (step x i)) ≤ r

variable {f : Frame} {P : Set Site}

private theorem walk_bound {x : Site} (hf : EdgeBound f P A) (h : x ≤ y) (hp : Set.Icc x y ⊆ P) :
    dist (f x) (f y) ≤ A * (length x y:ℝ) := by
  by_cases he : x = y
  · subst y
    simp [length]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hlo : x ≤ step x i := by
    intro k
    simp only [step,Pi.add_apply,Pi.single_apply]
    split <;> omega
  have hhi : step x i ≤ y := by
    intro k
    simp only [step,Pi.add_apply,Pi.single_apply]
    split
    · subst k
      have : x i ≤ y i := h i
      omega
    simpa using h k
  have hh := walk_bound hf hhi (Set.Icc_subset_Icc hlo le_rfl |>.trans hp)
  have he' := hf x (hp ⟨le_rfl,h⟩) i (hp ⟨hlo,hhi⟩)
  rw [length_step,Int.cast_sub,Int.cast_one] at hh
  linarith [dist_triangle (f x) (f (step x i)) (f y)]
termination_by (length x y).toNat
decreasing_by
  have hn := length_nonneg hhi
  rw [length_step] at hn ⊢
  omega

theorem EdgeBound.face (hf : EdgeBound f P A) (ha : 0 ≤ A)
    (he : Set.Icc (x ⊓ y) (x ⊔ y) ⊆ P) : dist (f x) (f y) ≤ 3*A*dist x y := by
  have hx := walk_bound hf (inf_le_left (a := x) (b := y))
    ((Set.Icc_subset_Icc le_rfl le_sup_left).trans he)
  have hy := walk_bound hf (inf_le_right (a := x) (b := y))
    ((Set.Icc_subset_Icc le_rfl le_sup_right).trans he)
  have hu : (length (x ⊓ y) x:ℝ) + (length (x ⊓ y) y:ℝ) ≤ 3 * dist x y := by
    rw [length,length,Int.cast_sum,Int.cast_sum,← Finset.sum_add_distrib]
    have hb (i : Fin 3) : ((x i - (x ⊓ y) i : ℤ):ℝ) + ((y i - (x ⊓ y) i : ℤ):ℝ) ≤
        dist x y := by
      apply le_trans _ (dist_le_pi_dist x y i)
      simp only [Pi.inf_apply,Int.cast_sub,Int.dist_eq,show ∀ a b : ℤ, a ⊓ b = min a b from fun _ _ => rfl,Int.cast_min]
      rcases le_total (x i:ℝ) (y i:ℝ) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith
      rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    exact (Finset.sum_le_sum fun i _ => hb i).trans_eq (by simp)
  linarith only [hx,hy,dist_triangle_left (f x) (f y) (f (x ⊓ y)),
    mul_le_mul_of_nonneg_left hu ha]

theorem rim_common (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b)
    (i : Fin 3) (hi : 0 < b i) (he : x i = 0 ∨ x i = b i) (he' : x i = y i) :
    Set.Icc (x ⊓ y) (x ⊔ y) ⊆ rim b := by
  rintro z ⟨hl,hu⟩
  refine ⟨⟨(le_inf hx.1 hy.1).trans hl,hu.trans (sup_le hx.2 hy.2)⟩,i,hi,?_⟩
  have h₁ := hl i
  have h₂ := hu i
  simp only [Pi.inf_apply,Pi.sup_apply,he',inf_idem,sup_idem] at h₁ h₂
  rwa [le_antisymm h₂ h₁,← he']


theorem EdgeBound.rim_lip (hf : EdgeBound f (rim b) (A/s)) (ha : 0 ≤ A) (hs : 0 < s)
    (hb : Shape s b) (hx : x ∈ rim b) (hy : y ∈ rim b) :
    dist (f x) (f y) ≤ (6*A+2)/s * dist x y := by
  have hr := div_nonneg ha hs.le
  have hd : 0 ≤ dist x y := dist_nonneg
  have hm : 6*(A/s)*dist x y ≤ (6*A+2)/s * dist x y := by
    apply mul_le_mul_of_nonneg_right _ hd
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  obtain ⟨hx,i,hi,hi'⟩ := hx
  obtain ⟨hy,j,hj,hj'⟩ := hy
  by_cases hij : i = j
  · subst j
    by_cases he : x i = y i
    · have h := hf.face hr (rim_common hx hy i hi hi' he)
      apply le_trans _ hm
      linarith [dist_nonneg (x := f x) (y := f y)]
    have hs' : s ≤ (b i:ℝ) := ((hb i).resolve_left hi.ne').1
    have he' : (b i:ℝ) ≤ dist x y := by
      apply le_trans _ (dist_le_pi_dist x y i)
      rw [Int.dist_eq]
      rcases hi' with hi'|hi' <;> rcases hj' with hj'|hj' <;>
        first | exact (he (hi'.trans hj'.symm)).elim |
          (rw [hi',hj',Int.cast_zero]; simp [le_abs_self])
    apply (dist_two _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs'.trans he') (by positivity : 0 ≤ (6*A+2)/s))
    rw [div_mul_cancel₀ _ hs.ne']
    linarith
  let z := Function.update x j (y j)
  have hz : z ∈ Set.Icc 0 b := by
    constructor
    · intro k
      by_cases hk : k = j
      · subst k; simpa [z] using hy.1 j
      simpa [z,hk] using hx.1 k
    intro k
    by_cases hk : k = j
    · subst k; simpa [z] using hy.2 j
    simpa [z,hk] using hx.2 k
  have hxz := hf.face hr (rim_common hx hz i hi hi' (by simp [z,hij]))
  have hyz := hf.face hr (rim_common hy hz j hj hj' (by simp [z]))
  have hd₁ : dist x z ≤ dist x y := by
    apply (dist_pi_le_iff hd).mpr
    intro k
    by_cases hk : k = j
    · subst k; simpa [z] using dist_le_pi_dist x y j
    simpa [z,hk]
  have hd₂ : dist y z ≤ dist x y := by
    apply (dist_pi_le_iff hd).mpr
    intro k
    by_cases hk : k = j
    · subst k; simpa [z]
    simpa [z,hk,dist_comm (y k)] using dist_le_pi_dist x y k
  have hn : 0 ≤ 3*(A/s) := by positivity
  apply le_trans _ hm
  linarith only [dist_triangle_right (f x) (f y) (f z),
    hxz.trans (mul_le_mul_of_nonneg_left hd₁ hn),hyz.trans (mul_le_mul_of_nonneg_left hd₂ hn)]

theorem extend_edges (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → ∀ b, Shape s b → ∀ f : Frame,
      EdgeBound f (rim b) (A/s) →
      ∃ g : Frame, Set.EqOn f g (rim b) ∧ EdgeBound g (Set.Icc 0 b) (B/s) := by
  obtain ⟨B,hB,h⟩ := extend_rim (show 0 ≤ 6*A+2 by positivity)
  refine ⟨B,hB,fun s hs b hb f hf => ?_⟩
  obtain ⟨g,hg,hd⟩ := h s hs b hb f (fun _ hx _ hy => hf.rim_lip ha hs hb hx hy)
  refine ⟨g,hg,fun x _ i _ => (hd x (step x i)).trans ?_⟩
  apply mul_le_of_le_one_right (by positivity)
  apply (dist_pi_le_iff zero_le_one).mpr
  intro k
  simp only [step,Pi.add_apply,Pi.single_apply,Int.dist_eq]
  split <;> norm_num

end KS.Gauge
