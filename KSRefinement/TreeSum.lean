import KSRefinement.CoverDecay

/-!
# Cancellation of gauge terms on the cover

Only gradients of point sources are tested. Absolute summability permits
grouping the two endpoints of every edge by vertex, also for potentials
with growth controlled by the exponential row weight.
-/

noncomputable section
namespace KS.Cover
open Finset Real Rooted

theorem hasSum_line {I : Type} (z : ℤ) {F : ℤ → I → ℝ} {a : ℤ → ℝ} {v : I → ℝ}
    (h : ∀ i, HasSum (fun e => F i e * v e) (a i)) :
    HasSum (fun e => line z (fun i => F i e) * v e) (line z a) := by
  have hs := hasSum_sum (s := segment z) (f := fun i e => F i e * v e)
    (a := a) fun i _ => h i
  by_cases hz : 0 ≤ z
  · simpa only [line,if_pos hz,sum_mul] using hs
  simpa only [line,if_neg hz,neg_mul,sum_mul] using hs.neg

variable {T : Edge → Edge → ℝ} {v A : Field}

theorem hasSum_path (h : ∀ i, HasSum (fun e => T i e * v e) (A i)) (x : Site) :
    HasSum (fun e => path (fun i => T i e) x * v e) (path A x) := by
  have aux (z : ℤ) (f : ℤ → Edge) :=
    hasSum_line (F := fun i => T (f i)) (a := fun i => A (f i)) (v := v) z (fun i => h _)
  simpa only [path,add_mul] using
    ((aux (x 0) (fun i => (point i 0 0,0))).add
    (aux (x 1) (fun i => (point (x 0) i 0,1)))).add
    (aux (x 2) (fun i => (point (x 0) (x 1) i,2)))

theorem hasSum_tree (h : ∀ i, HasSum (fun e => T i e * v e) (A i)) (i : Edge) :
    HasSum (fun e => rooted T i e * v e) (tree A i) := by
  simpa only [rooted,tree_apply,add_mul,sub_mul] using
    ((hasSum_path h i.1).add (h i)).sub (hasSum_path h (step i.1 i.2))

def spike (x : Site) : Site → ℝ := fun y => if y = x then 1 else 0

/-- Infinitesimal gauge covariance tested at one vertex at a time. -/
def GaugeRows (T : Edge → Edge → ℝ) : Prop :=
  ∀ x : Site, ∃ g : Site → ℝ, ∀ i, HasSum (fun e => T i e * grad (spike x) e) (grad g i)

def ClosedRow (w : Field) : Prop :=
  ∀ x : Site, HasSum (fun e => w e * grad (spike x) e) 0

theorem GaugeRows.closed (h : GaugeRows T) (i : Edge) : ClosedRow (rooted T i) := by
  intro x
  obtain ⟨g,hg⟩ := h x
  simpa only [tree_grad,Pi.zero_apply] using
    hasSum_tree (T := T) (v := grad (spike x)) (A := grad g) hg i

private theorem collect {w : Field} {g : Site → ℝ} {p : Edge → Site} {a : ℝ}
    (h : HasSum (fun e => w e * g (p e)) a) :
    HasSum (fun z : Site × Edge => w z.2 * spike z.1 (p z.2) * g z.1) a := by
  let f (e : Edge) : Site × Edge := (p e,e)
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  refine (hi.hasSum_iff ?_).mp ?_
  · rintro ⟨x,e⟩ hx
    have he : p e ≠ x := fun he => hx ⟨e,Prod.ext he rfl⟩
    simp [spike,he]
  simpa only [Function.comp_def,f,spike,if_true,mul_one] using h

theorem ClosedRow.kill {w : Field} (h : ClosedRow w) {g : Site → ℝ}
    (ht : Summable (fun e : Edge => w e * g (step e.1 e.2)))
    (hs : Summable (fun e : Edge => w e * g e.1)) :
    HasSum (fun e => w e * grad g e) 0 := by
  have hb := (collect (p := fun e => step e.1 e.2) (g := g) ht.hasSum).sub
    (collect (p := fun e => e.1) (g := g) hs.hasSum)
  have hz := hb.prod_fiberwise (g := fun _ => (0:ℝ)) (fun x => by
    simpa only [grad,mul_sub,sub_mul,zero_mul] using (h x).mul_right (g x))
  have he := hz.unique (hasSum_zero (α := ℝ))
  have hu := ht.hasSum.sub hs.hasSum
  rw [he] at hu
  simpa only [grad,mul_sub] using hu

theorem size_step (x : Site) (i : Fin 3) : size (step x i) ≤ size x + 1 := by
  apply (size_add _ _).trans
  apply Nat.add_le_add_left
  apply Finset.sup_le_iff.mpr
  intro j _
  by_cases hj : j = i <;> simp [Pi.single_apply,hj]

theorem ClosedRow.weighted {w : Field} {μ : ℝ} (h : ClosedRow w)
    (hm : 0 < μ) (hw : Summable (fun e => weight μ edgeRadius e * |w e|))
    {g : Site → ℝ} {C : ℝ} (hc : 0 ≤ C) (hg : ∀ x, |g x| ≤ C * weight μ size x) :
    HasSum (fun e => w e * grad g e) 0 := by
  have aux (p : Edge → Site) (hp : ∀ e, size (p e) ≤ edgeRadius e + 1) :
      Summable (fun e => w e * g (p e)) := by
    refine Summable.of_norm_bounded _ (hw.mul_left (C * exp μ)) ?_
    intro e
    have hle : weight μ size (p e) ≤ weight μ edgeRadius e * exp μ := by
      rw [weight,weight,← exp_add,exp_le_exp]
      have hh := mul_le_mul_of_nonneg_left (by exact_mod_cast hp e :
        (size (p e) : ℝ) ≤ (edgeRadius e : ℝ)+1) hm.le
      simpa only [mul_add,mul_one] using hh
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left ((hg _).trans
      (mul_le_mul_of_nonneg_left hle hc)) (abs_nonneg (w e))).trans_eq (by ring)
  exact h.kill (aux _ (fun _ => size_step _ _)) (aux _ (fun _ => Nat.le_succ _))


theorem path_bound {B : ℝ} (hb : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) (x : Site) :
    |path v x| ≤ 3 * B * size x := by
  have aux (i : Fin 3) (f : ℤ → Edge) :
      |line (x i) (fun j => v (f j))| ≤ (size x:ℝ) * B := by
    refine (abs_line _ _).trans ((sum_le_sum (g := fun _ => B) fun j _ => hv (f j)).trans ?_)
    rw [sum_const,card_segment,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast coord_le x i) hb
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (aux 0 (fun i => (point i 0 0,0))) (aux 1 (fun i => (point (x 0) i 0,1)))))
    (aux 2 (fun i => (point (x 0) (x 1) i,2)))).trans_eq ?_)
  ring

theorem size_exp {μ : ℝ} (hm : 0 < μ) (x : Site) :
    (size x:ℝ) ≤ μ⁻¹ * weight μ size x := by
  rw [← div_eq_inv_mul,le_div_iff₀ hm,mul_comm]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem ClosedRow.kill_path {w : Field} {μ : ℝ} (h : ClosedRow w)
    (hm : 0 < μ) (hw : Summable (fun e => weight μ edgeRadius e * |w e|))
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    HasSum (fun e => w e * grad (path v) e) 0 := by
  apply h.weighted hm hw (by positivity : 0 ≤ 3 * B * μ⁻¹)
  intro x
  rw [mul_assoc]
  exact (path_bound hb hv x).trans
    (mul_le_mul_of_nonneg_left (size_exp hm x) (by positivity))

theorem tree_compose {μ n C : ℝ} {P Q R : Edge → Edge → ℝ}
    (hP : LiftBound edgeRadius μ n C (rooted P)) (hg : GaugeRows P)
    (hQ : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ e, |Q e j| ≤ B)
    (he : ∀ i j, HasSum (fun e => P i e * Q e j) (R i j)) (i j : Edge) :
    HasSum (fun e => rooted P i e * rooted Q e j) (rooted R i j) := by
  obtain ⟨B,hb,hq⟩ := hQ j
  have hz := (hg.closed i).kill_path (v := fun e => Q e j)
    hP.decay (hP.leg i).weighted.summable hb hq
  have hs := hasSum_tree (T := P) (A := fun e => R e j) (v := fun e => Q e j)
    (fun e => he e j) i
  simpa only [rooted,tree,Pi.sub_apply,mul_sub,sub_zero] using hs.sub hz

end KS.Cover
