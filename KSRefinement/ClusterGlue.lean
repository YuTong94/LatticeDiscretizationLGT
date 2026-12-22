import KSRefinement.ClusterWeight

/-!
# Gluing two kernels along shared locations

The two lists may share several labels and allow self-identifications.
One shared label pays for the attached factor. All other equalities can
only reduce the sum. The output may be pinned in either factor.
-/

noncomputable section
namespace KS.Cluster
open Rooted Real
open scoped Classical

variable {X I J K : Type} {u : I → K} {v : J → K}

/-- The output contains exactly the union of the two lists, with at
least one common slot. -/
structure Overlap (u : I → K) (v : J → K) : Prop where
  cover : ∀ k, (∃ i, u i = k) ∨ (∃ j, v j = k)
  shared : ∃ i j, u i = v j

theorem Overlap.swap (h : Overlap u v) : Overlap v u := by
  obtain ⟨i,j,he⟩ := h.shared
  exact ⟨fun k => (h.cover k).symm,j,i,he.symm⟩

theorem Overlap.injective (h : Overlap u v) :
    Function.Injective (fun x : K → X => (x ∘ u,x ∘ v)) := by
  intro x y he
  funext k
  rcases h.cover k with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact congrFun (congrArg Prod.fst he) i
  exact congrFun (congrArg Prod.snd he) j

def glue (u : I → K) (v : J → K) (f : Array X I) (g : Array X J) : Array X K :=
  fun x => f (x ∘ u) * g (x ∘ v)

theorem glue_swap (u : I → K) (v : J → K) (f : Array X I) (g : Array X J) :
    glue u v f g = glue v u g f := funext fun _ => mul_comm _ _

variable [Fintype I] [Fintype J] [Fintype K]
variable {D : Distance X} {μ A B : ℝ} {f : Array X I} {g : Array X J}

theorem Overlap.diam (h : Overlap u v) (D : Distance X) (x : K → X) :
    D.diam x ≤ D.diam (x ∘ u) + D.diam (x ∘ v) := by
  obtain ⟨i,j,he⟩ := h.shared
  have cross (p : I) (q : J) : D.d (x (u p)) (x (v q)) ≤
      D.diam (x ∘ u) + D.diam (x ∘ v) := by
    refine (D.triangle _ (x (u i)) _).trans (Nat.add_le_add (D.le_diam (x ∘ u) p i) ?_)
    rw [he]
    exact D.le_diam (x ∘ v) j q
  apply D.diam_le
  intro a b
  rcases h.cover a with ⟨p,rfl⟩|⟨p,rfl⟩ <;> rcases h.cover b with ⟨q,rfl⟩|⟨q,rfl⟩
  · exact (D.le_diam (x ∘ u) p q).trans (Nat.le_add_right _ _)
  · exact cross p q
  · rw [D.symm]
    exact cross q p
  exact (D.le_diam (x ∘ v) p q).trans (Nat.le_add_left _ _)

theorem Overlap.weight (h : Overlap u v) (D : Distance X) (hm : 0 ≤ μ) (x : K → X) :
    D.w μ x ≤ D.w μ (x ∘ u) * D.w μ (x ∘ v) := by
  unfold Distance.w
  rw [← exp_add,← mul_add,← Nat.cast_add]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.diam D x)) hm)

private theorem Bound.left (hf : Bound D μ f A) (hg : Bound D μ g B)
    (hm : 0 ≤ μ) (h : Overlap u v) (l : I) (a : X) :
    Mass (D.pin μ (glue u v f g) (u l) a) (A*B) := by
  obtain ⟨i,j,he⟩ := h.shared
  have hh := (hf.mass l a).branch (F := fun y => D.pin μ g j (y i)) hg.nonneg
    (fun y => hg.mass j (y i))
  refine hh.inject _ h.injective (D.pin_nonneg _ _ _ _) fun x => ?_
  simp only [Distance.pin,Function.comp_apply,glue,abs_mul]
  rw [ite_eq_left (congrArg x he.symm)]
  split
  · exact (mul_le_mul_of_nonneg_right (h.weight D hm x)
      (mul_nonneg (abs_nonneg (f (x ∘ u))) (abs_nonneg (g (x ∘ v))))).trans_eq (by ring)
  rw [zero_mul]

theorem Bound.glue (hf : Bound D μ f A) (hg : Bound D μ g B)
    (hm : 0 ≤ μ) (h : Overlap u v) : Bound D μ (glue u v f g) (A*B) := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg,fun k a => ?_⟩
  rcases h.cover k with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact hf.left hg hm h i a
  rw [glue_swap,mul_comm]
  exact hg.left hf hm h.swap j a

end KS.Cluster
