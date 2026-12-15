import KSRefinement.PairComparison

/-!
# Restricting contractions to a common box

Identify only the coordinates in the two retained balls. The labels of
the other contractions, including repeated coordinates, are unchanged.
-/
noncomputable section
namespace KS.Shell
open Finset Real PairWord
open scoped Classical

abbrev LocalIndex {I Z : Type} [PseudoMetricSpace Z] (p : I → Z) (z : Z) (R : ℝ) :=
  {i : I // dist z (p i) ≤ R}

variable {I J X Y Z W : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {p' : J → W} {z : Z} {z' : W} {R θ G C ε : ℝ}
  {anchor : I → X} {anchor' : J → Y} {x : X} {y : Y}
  {q : I → J → Prop} {n d L : ℕ} {v : ℕ → Row I → ℝ} {u : ℕ → Row J → ℝ}

namespace PairWord

def embed (w : PairWord (LocalIndex p z R) L n) : PairWord I L n :=
  fun a => ((w a).1.val,(w a).2)

omit [Fintype I] [DecidableEq I] in
theorem embed_injective : Function.Injective
    (embed (p := p) (z := z) (R := R) (L := L) (n := n)) := by
  intro w w' h
  funext a
  have he := congrFun h a
  have hh := congrArg Prod.snd he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) hh

omit [DecidableEq I] in
theorem sum_embed (p : I → Z) (z : Z) (R : ℝ) (f : PairWord I L n → ℝ) :
    (∑ w, if retained p z R w then f w else 0) =
      ∑ w : PairWord (LocalIndex p z R) L n, f (embed w) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun w _ => embed w) (fun w _ => mem_filter.mpr
    ⟨mem_univ _,fun a => (w a).1.property⟩) (fun _ _ _ _ he => embed_injective he) ?_
    (fun _ _ => rfl)
  intro w hw
  exact ⟨fun a => (⟨(w a).1,(mem_filter.mp hw).2 a⟩,(w a).2),mem_univ _,rfl⟩

def transport (e : LocalIndex p z R ≃ LocalIndex p' z' R) (L n : ℕ) :
    PairWord (LocalIndex p z R) L n ≃ PairWord (LocalIndex p' z' R) L n :=
  (Equiv.refl _).arrowCongr (e.prodCongr (Equiv.refl _))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem transport_related (e : LocalIndex p z R ≃ LocalIndex p' z' R)
    (he : ∀ a, q a.val (e a).val) (w : PairWord (LocalIndex p z R) L n) :
    Related q (embed w) (embed (transport e L n w)) :=
  fun a => ⟨he (w a).1,rfl⟩

end PairWord

theorem near_eq (anchor : I → X) (p : I → Z) (z : Z) (v : ℕ → Row I → ℝ)
    (R : ℝ) (d : ℕ) (x : X) :
    nearSource anchor p z v R d x =
      ∑ m ∈ range 5, ∑ n ∈ range 4, ∑ w : PairWord (LocalIndex p z R) 5 (n+1),
        if anchor (w 0).1.val = x then contribution v (v m) m (embed w) d else 0 := by
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  refine Eq.trans ?_ (sum_embed p z R (fun w : PairWord I 5 (n+1) =>
    if anchor (w 0).1 = x then contribution v (v m) m w d else 0))
  exact sum_congr rfl fun w _ => by
    by_cases h : retained p z R w <;> simp [h]

omit [DecidableEq I] in
theorem card_near (hg : GrowthAt p θ G) (ht : 0 ≤ θ) (z : Z) (R : ℝ) :
    (Fintype.card (LocalIndex p z R):ℝ) ≤ G * exp (θ*R) := by
  let f (i : I) := exp (-θ * dist z (p i))
  have hs : ∑ i : LocalIndex p z R, f i.val ≤ G :=
    (Decay.sum_injection_le _ Subtype.val_injective f (fun _ => (exp_pos _).le)).trans (hg z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
  rw [sum_mul]
  have hh : (∑ _ : LocalIndex p z R, (1:ℝ)) = Fintype.card (LocalIndex p z R) := by simp
  rw [← hh]
  refine sum_le_sum fun i _ => ?_
  unfold f
  rw [← exp_add]
  apply one_le_exp
  linarith [mul_le_mul_of_nonneg_left i.property ht]

theorem near_comparison (hv : VertexMatch q ε C v u d) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (e : LocalIndex p z R ≃ LocalIndex p' z' R) (hq : ∀ a, q a.val (e a).val)
    (ha : ∀ a, anchor a.val = x ↔ anchor' (e a).val = y) :
    |nearSource anchor p z v R d x - nearSource anchor' p' z' u R d y| ≤
      pairCost C (Fintype.card (LocalIndex p z R)) * ε := by
  rw [near_eq,near_eq,pairCost,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  rw [← (transport e 5 (n+1)).sum_comp (fun w =>
      if anchor' (w 0).1.val = y then contribution u (u m) m (embed w) d else 0),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => cost C (n+1) * ε) fun w _ => ?_).trans_eq ?_)
  · have hw : anchor' ((transport e 5 (n+1) w) 0).1.val = y ↔ anchor (w 0).1.val = x :=
      (ha (w 0).1).symm
    dsimp only
    rw [if_congr hw rfl rfl]
    split
    · exact contribution_match hv he hc (transport_related e hq w) m
        (by rw [mem_range] at hn; omega)
    rw [sub_self,abs_zero]
    exact mul_nonneg (cost_nonneg hc _) he
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [PairWord,Contraction,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option]
  push_cast
  ring

end KS.Shell
