import KSRefinement.CoverFilling

/-!
# Exponential sums on the unwrapped three-dimensional lattice

The center can be shifted without changing the sum. This yields the
weighted row estimate from pointwise Gaussian gradient decay, with
constants independent of the blocking factor and the number of cells.
-/

noncomputable section
namespace KS.Cover
open Finset Real Rooted

private theorem signed_decay {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun i : ℤ => exp (-(i.natAbs:ℝ)*δ)) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-δ)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast,← Real.exp_natCast_mul,
    mul_neg,neg_mul] using hg

def volume (δ : ℝ) : ℝ := ∑' e : Edge, exp (-δ * edgeRadius e)

theorem volume_nonneg (δ : ℝ) : 0 ≤ volume δ := tsum_nonneg fun _ => (exp_pos _).le

theorem summable_volume {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun e : Edge => exp (-δ * edgeRadius e)) := by
  let f := fun i : ℤ => exp (-(i.natAbs:ℝ)*(δ/3))
  have hf : Summable f := signed_decay (by positivity)
  let g := tensor (k := 3) (fun _ => f)
  have hg : Summable g := (tensor_sum (k := 3) (F := fun _ => f)
    (a := fun _ => ∑' i, f i) fun _ => hf.hasSum).summable
  have one : Summable (fun _ : Fin 3 => (1:ℝ)) := (hasSum_fintype _).summable
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _
    (hg.mul_of_nonneg one (fun x => prod_nonneg fun _ _ => (exp_pos _).le) (fun _ => zero_le_one))
  rintro ⟨x,i⟩
  change exp (-δ * size x) ≤ (∏ j : Fin 3, exp (-((x j).natAbs:ℝ)*(δ/3))) * 1
  rw [mul_one,← exp_sum,exp_le_exp]
  have h : (∑ _j : Fin 3, -((size x):ℝ)*(δ/3)) = -δ * size x := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rw [← h]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (neg_le_neg (by exact_mod_cast coord_le x j)) (by positivity)

theorem centered_mass {δ : ℝ} (hδ : 0 < δ) (z : Site) :
    Mass (fun e : Edge => exp (-δ * size (e.1 - z))) (volume δ) := by
  let E : Edge ≃ Edge := (Equiv.subRight z).prodCongr (Equiv.refl _)
  have h := E.hasSum_iff.mpr (summable_volume hδ).hasSum
  exact ⟨fun _ => (exp_pos _).le,h.summable,h.tsum_eq.le⟩

variable {α γ μ A : ℝ} {n : ℕ} {u : Child n} {T : Edge → Edge → ℝ}

/-- The first-difference part of (G3) in angle units. The bound refers
to a single coarse input, with no summation over coarse links. -/
def GradientBound (α A : ℝ) {n : ℕ} (u : Child n) (T : Edge → Edge → ℝ) : Prop :=
  ∀ (x : Site) (i j : Fin 3) (e : Edge),
    |T (step x i,j) e - T (x,j) e| ≤ A * (n:ℝ)^(-2:ℝ) *
      exp (-α * size (e.1 - ancestor u x))

def circulation (T : Edge → Edge → ℝ) (f : Face) (e : Edge) :=
  curl (fun i => T i e) f

theorem curl_le (h : GradientBound α A u T) (f : Face) (e : Edge) :
    |circulation T f e| ≤ 2 * A * (n:ℝ)^(-2:ℝ) * exp (-α * distTo u f e) := by
  rcases f with ⟨x,i,j⟩
  have he : circulation T (x,i,j) e = (T (step x i,j) e - T (x,j) e) -
      (T (step x j,i) e - T (x,i) e) := by simp only [circulation,curl]; ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (h x i j e) (h x j i e)).trans_eq ?_)
  simp only [distTo]
  ring

/-- The circulation bound (1), now summed against the exponential weight. -/
theorem circulation_mass (h : GradientBound α A u T) (ha : 0 ≤ A) (hg : γ < α) (f : Face) :
    Mass (fun e => weight γ (distTo u f) e * |circulation T f e|)
      (2*A*volume (α-γ) * (n:ℝ)^(-2:ℝ)) := by
  have hs := (centered_mass (sub_pos.mpr hg) (ancestor u f.1)).scale
    (by positivity : 0 ≤ 2*A*(n:ℝ)^(-2:ℝ))
  refine (hs.smaller (fun _ => mul_nonneg (weight_pos _ _ _).le (abs_nonneg _)) ?_).mono
    (le_of_eq (by ring))
  intro e
  refine (mul_le_mul_of_nonneg_left (curl_le h f e) (weight_pos _ _ _).le).trans_eq ?_
  rw [mul_left_comm,weight,← exp_add]
  congr 2
  unfold distTo
  ring

def rooted (T : Edge → Edge → ℝ) (i j : Edge) : ℝ := tree (fun e => T e j) i

def filling (hn : 0 < n) (h : GradientBound α A u T) (ha : 0 ≤ A) (hg : γ < α) (i : Edge) :
    Filling edgeRadius γ (n:ℝ) 2 (2*A*volume (α-γ)) 1 (edgeRadius i) (rooted T i) where
  J := ℤ ⊕ ℤ
  s := (patch i).s
  d j := distTo u ((patch i).face j)
  curl j := circulation T ((patch i).face j)
  count := by
    have hh : ((patch i).s.card:ℝ) ≤ 2 * (edgeRadius i:ℝ) := by exact_mod_cast (patch i).count
    nlinarith [sq_nonneg (edgeRadius i:ℝ)]
  centers j hj e := center_bound hn u _ e ((patch i).inside _ hj)
  gaussian j _ := circulation_mass h ha hg _
  stokes e := (patch i).stokes (fun z => T z e)

def treeConstant (α μ : ℝ) := exp (μ*1) * 2 * (2 * volume (α-μ))

theorem tree_bound (hn : 2 ≤ n) (h : GradientBound α A u T) (ha : 0 ≤ A)
    (hm : 0 < μ) (hg : μ < α) :
    LiftBound edgeRadius μ (n:ℝ) (treeConstant α μ * A) (rooted T) := by
  have hV := volume_nonneg (α-μ)
  have hh := from_circulations hm le_rfl (by exact_mod_cast hn : 2 ≤ (n:ℝ))
    (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 2*A*volume (α-μ)) zero_le_one
    (P := rooted T) (filling (by omega) h ha hg)
  rwa [show exp (μ*1) * 2 * (2*A*volume (α-μ)) = treeConstant α μ * A from
    by unfold treeConstant; ring] at hh

end KS.Cover
