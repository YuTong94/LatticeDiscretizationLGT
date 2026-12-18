import KSRefinement.ImplicitBound

/-!
# Smoothness of a specified implicit solution

The derivative in the dependent variable may act between different
Banach spaces. Near the point the intended solution can be identified
either by continuity or by uniqueness among nearby solutions.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Finset
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {A B C D : ℝ} {x : E}

variable {f : E → F} {P : E × F → G} {T : G →L[ℝ] F}

def graphEquiv (L : E × F →L[ℝ] G) (T : G →L[ℝ] F)
    (hl : ∀ v, T (L (0,v)) = v) (hr : ∀ w, L (0,T w) = w) :
    (E × F) ≃L[ℝ] (E × G) :=
  ContinuousLinearEquiv.ofContinuousLinearMap ((ContinuousLinearMap.fst ℝ E F).prod L)
    ((ContinuousLinearMap.fst ℝ E G).prod (T.comp
      (ContinuousLinearMap.snd ℝ E G - (L.comp (ContinuousLinearMap.inl ℝ E F)).comp
        (ContinuousLinearMap.fst ℝ E G))))
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨x,w⟩
      change (x,L (x,T (w-L (x,0)))) = (x,w)
      rw [show (x,T (w-L (x,0))) = (x,0) + (0,T (w-L (x,0))) by simp,map_add,hr]
      simp)
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      change (x,T (L (x,y) - L (x,0))) = (x,y)
      rw [← map_sub,show (x,y) - (x,0) = (0,y) by simp,hl])

def Selected (P : E × F → G) (f : E → F) (x : E) : Prop :=
  ContinuousAt f x ∨ ∀ᶠ z in 𝓝 (x,f x), P z = 0 → f z.1 = z.2

variable [CompleteSpace E] [CompleteSpace F]

theorem implicit_smooth (hP : ContDiffAt ℝ (↑(n+1:ℕ)) P (x,f x))
    (he : ∀ᶠ y in 𝓝 x, P (y,f y) = 0) (hs : Selected P f x)
    (hl : ∀ v, T (alongGraph P f x (0,v)) = v)
    (hr : ∀ w, alongGraph P f x (0,T w) = w) :
    ContDiffAt ℝ (↑(n+1:ℕ)) f x := by
  let z := (x,f x)
  let K := fun p : E × F => (p.1,P p)
  let L := graphEquiv (alongGraph P f x) T hl hr
  have hd : HasFDerivAt K (L : E × F →L[ℝ] E × G) z :=
    hasFDerivAt_fst.prodMk (hP.differentiableAt (by simp)).hasFDerivAt
  have hc : ContDiffAt ℝ (↑(n+1:ℕ)) K z := contDiffAt_fst.prodMk hP
  have hn : (↑(n+1:ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hi := hc.hasStrictFDerivAt hd hn
  let a := hi.localInverse K L z
  let b := fun y : E => (y,(0:G))
  have hb : ContDiffAt ℝ (↑(n+1:ℕ)) b x := contDiffAt_id.prodMk contDiffAt_const
  have hk : b x = K z := Prod.ext rfl he.self_of_nhds.symm
  have ha : ContDiffAt ℝ (↑(n+1:ℕ)) a (b x) := by
    rw [hk]
    exact hc.to_localInverse hd hn
  apply (ha.comp x hb).snd.congr_of_eventuallyEq
  rcases hs with h|h
  · have ht : ContinuousAt (fun y => (y,f y)) x := continuousAt_id.prodMk h
    filter_upwards [ht.eventually hi.eventually_left_inverse,he] with y hy hy'
    have hj : K (y,f y) = b y := Prod.ext rfl hy'
    change a (K (y,f y)) = (y,f y) at hy
    rw [hj] at hy
    exact (congrArg Prod.snd hy).symm
  have ht : Tendsto b (𝓝 x) (𝓝 (K z)) := hk ▸ hb.continuousAt.tendsto
  have h' : Tendsto a (𝓝 (K z)) (𝓝 z) := by
    have h' := hi.to_localInverse.continuousAt.tendsto
    rwa [hi.localInverse_apply_image] at h'
  filter_upwards [ht.eventually hi.eventually_right_inverse,(h'.comp ht).eventually h] with y hy hy'
  have h₁ : (a (b y)).1 = y := congrArg Prod.fst hy
  have h₂ : P (a (b y)) = 0 := congrArg Prod.snd hy
  exact (congrArg f h₁).symm.trans (hy' h₂)

theorem selected_bound (hP : AtBound (n+1) P (x,f x) A)
    (he : ∀ᶠ y in 𝓝 x, P (y,f y) = 0) (hs : Selected P f x)
    (hl : ∀ v, T (alongGraph P f x (0,v)) = v)
    (hr : ∀ w, alongGraph P f x (0,T w) = w) (hc : ‖T‖ ≤ C)
    (hx : ‖x‖ ≤ B) (hf : ‖f x‖ ≤ B) : AtBound (n+1) f x (implicitCost A B C (n+1)) :=
  implicit_bound hP (implicit_smooth hP.smooth he hs hl hr) he hl hc hx hf

end KS.Smooth
