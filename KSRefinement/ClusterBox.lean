import KSRefinement.ClusterCompression

/-!
# Counting locations in tree path terms

For each fixed derivative order, the number of configurations left
after fixing any one location is polynomial in the unwrapped radius.
The pinned slot may be a field derivative rather than the old root.
-/

noncomputable section
namespace KS.Cluster
open Rooted Finset
open Cover (Component Site size cell)
open scoped Classical

variable {I : Type} [Fintype I]

abbrev Code (r : ℕ) := (Fin 3 → Fin (2*r+1)) × Fin 3 × Fin 3

def encode (r : ℕ) (z : Component) (y : {y : Component // cover.d y z ≤ r}) :
    Code r := by
  refine (fun i => ⟨(y.val.1.1 i - z.1.1 i + r).toNat,?_⟩,y.val.1.2,y.val.2)
  have he : (y.val.1.1 i - z.1.1 i).natAbs ≤ r :=
    (Cover.coord_le (y.val.1.1-z.1.1) i).trans y.property
  omega

theorem encode_inj (r : ℕ) (z : Component) : Function.Injective (encode r z) := by
  rintro ⟨⟨⟨x,i⟩,a⟩,hx⟩ ⟨⟨⟨y,j⟩,b⟩,hy⟩ h
  have e : i = j := congrArg (fun w => w.2.1) h
  have f : a = b := congrArg (fun w => w.2.2) h
  have g : x = y := by
    funext k
    have h₁ : (x k - z.1.1 k).natAbs ≤ r := (Cover.coord_le (x-z.1.1) k).trans hx
    have h₂ : (y k - z.1.1 k).natAbs ≤ r := (Cover.coord_le (y-z.1.1) k).trans hy
    have he : (x k - z.1.1 k + r).toNat = (y k - z.1.1 k + r).toNat :=
      congrArg (fun w => (w.1 k).val) h
    omega
  exact Subtype.ext (Prod.ext (Prod.ext g e) f)

theorem box_count (r : ℕ) (z : Component) (s : Finset (I → Component))
    (hs : ∀ x ∈ s, ∀ i, cover.d (x i) z ≤ r) :
    s.card ≤ ((2*r+1)^3 * 9)^Fintype.card I := by
  let p (x : s) (i : I) := encode r z ⟨x.val i,hs _ x.property i⟩
  have h : Function.Injective p := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (encode_inj r z (congrFun he i)))
  have hh := Fintype.card_le_of_injective p h
  simpa only [Fintype.card_coe,Fintype.card_fun,Code,Fintype.card_prod,Fintype.card_fin]
    using hh

theorem box_mass (D : Distance Component) {r : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (f : Array Component I) (hf : ∀ x, |f x| ≤ A)
    (hd : ∀ x, f x ≠ 0 → cover.diam x ≤ r) :
    Bound D 0 f ((((2*(r:ℝ)+1)^3 * 9)^Fintype.card I) * A) := by
  refine ⟨by positivity,fun i z => Mass.of_sums (D.pin_nonneg _ _ _ _) fun s => ?_⟩
  let t := s.filter (fun x => x i = z ∧ f x ≠ 0)
  have hc := box_count r z t (by
    intro x hx j
    obtain ⟨_,he,hg⟩ := mem_filter.mp hx
    rw [← he]
    exact (cover.le_diam x j i).trans (hd x hg))
  have hh : (t.card:ℝ) ≤ ((2*(r:ℝ)+1)^3 * 9)^Fintype.card I := by exact_mod_cast hc
  have heq : (∑ x ∈ t, D.pin 0 f i z x) = ∑ x ∈ s, D.pin 0 f i z x := by
    apply sum_subset (filter_subset _ _)
    intro x hx hxt
    by_cases he : x i = z
    · have hz : f x = 0 := by
        by_contra hn
        exact hxt (mem_filter.mpr ⟨hx,he,hn⟩)
      simp [Distance.pin,hz]
    simp [Distance.pin,he]
  rw [← heq]
  refine (sum_le_sum (g := fun _ => A) ?_).trans ?_
  · intro x hx
    obtain ⟨_,he,_⟩ := mem_filter.mp hx
    simpa [Distance.pin,he,Distance.w] using hf x
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hh ha

end KS.Cluster
