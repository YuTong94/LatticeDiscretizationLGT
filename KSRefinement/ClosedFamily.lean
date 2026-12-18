import KSRefinement.CurlExtraction

/-!
# Gauge cancellation for vector-valued response rows

Each vertex is tested by comparing the three incoming and three
outgoing responses. This finite criterion commutes with all additive
operations and with pointwise convergent series.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge ClosedRow spike grad step)
open Finset

def Balanced {E : Type} [AddCommMonoid E] (f : Edge → E) :=
  ∀ x : Site, ∑ i, f (back x i,i) = ∑ i, f (x,i)

variable {E F : Type} [AddCommMonoid E] [AddCommMonoid F] {f g : Edge → E}

theorem Balanced.map (h : Balanced f) (L : E →+ F) : Balanced (fun b => L (f b)) := by
  intro x
  rw [← map_sum,← map_sum,h x]

theorem Balanced.add (hf : Balanced f) (hg : Balanced g) : Balanced (fun b => f b + g b) := by
  intro x
  rw [sum_add_distrib,sum_add_distrib,hf x,hg x]

theorem Balanced.pair {g : Edge → F} (hf : Balanced f) (hg : Balanced g) :
    Balanced (fun b => (f b,g b)) := by
  intro x
  exact Prod.ext (by simp only [Prod.fst_sum,hf x]) (by simp only [Prod.snd_sum,hg x])

theorem Balanced.fst {f : Edge → E × F} (h : Balanced f) : Balanced (fun b => (f b).1) :=
  h.map (AddMonoidHom.fst _ _)

theorem Balanced.snd {f : Edge → E × F} (h : Balanced f) : Balanced (fun b => (f b).2) :=
  h.map (AddMonoidHom.snd _ _)

theorem balanced_pi {X : Type} {f : Edge → X → E} :
    Balanced f ↔ ∀ x, Balanced (fun b => f b x) := by
  constructor
  · intro h x y
    simpa only [sum_apply] using! congrFun (h y) x
  intro h y
  funext x
  simpa only [Finset.sum_apply] using h x y

theorem Balanced.atIndex {X : Type} {f : Edge → X → E} (h : Balanced f) (x : X) :
    Balanced (fun b => f b x) := balanced_pi.mp h x

theorem Balanced.limit [TopologicalSpace E] [T2Space E] [ContinuousAdd E]
    {u : ℕ → Edge → E} (h : ∀ n, Balanced (u n)) (hs : ∀ b, HasSum (fun n => u n b) (f b)) :
    Balanced f := by
  intro x
  have h₁ := hasSum_sum (s := univ) (fun i _ => hs (back x i,i))
  have h₂ := hasSum_sum (s := univ) (fun i _ => hs (x,i))
  exact h₁.unique (h₂.congr_fun fun n => h n x)

theorem incoming (w : Cover.Field) (x : Site) :
    HasSum (fun b : Edge => w b * spike x (step b.1 b.2)) (∑ i, w (back x i,i)) := by
  let p := fun i => (back x i,i)
  have hi : Function.Injective p := fun _ _ h => congrArg Prod.snd h
  refine (hi.hasSum_iff ?_).mp ?_
  · rintro ⟨y,i⟩ hy
    have h : step y i ≠ x := by
      rintro rfl
      exact hy ⟨i,by simp [p]⟩
    simp [spike,h]
  simpa only [Function.comp_def,p,step_back,spike,ite_true,mul_one] using
    hasSum_fintype (fun i => w (back x i,i))

theorem outgoing (w : Cover.Field) (x : Site) :
    HasSum (fun b : Edge => w b * spike x b.1) (∑ i, w (x,i)) := by
  let p := fun i : Fin 3 => (x,i)
  have hi : Function.Injective p := fun _ _ h => congrArg Prod.snd h
  refine (hi.hasSum_iff ?_).mp ?_
  · rintro ⟨y,i⟩ hy
    have h : y ≠ x := by rintro rfl; exact hy ⟨i,rfl⟩
    simp [spike,h]
  simpa only [Function.comp_def,p,spike,ite_true,mul_one] using
    hasSum_fintype (fun i => w (x,i))

theorem balanced_iff {w : Cover.Field} : Balanced w ↔ ClosedRow w := by
  have h (x : Site) : HasSum (fun b => w b * grad (spike x) b)
      ((∑ i, w (back x i,i)) - ∑ i, w (x,i)) := by
    simpa only [grad,mul_sub] using (incoming w x).sub (outgoing w x)
  constructor
  · intro hb x
    simpa only [hb x,sub_self] using h x
  exact fun hc x => sub_eq_zero.mp ((h x).unique (hc x))

end KS.SlabTime
