import KSRefinement.ReflectionGlue
import KSRefinement.KernelCycle

/-!
# Stability under integration over intermediate slices
-/

noncomputable section
namespace KS.RP.Factors
open MeasureTheory Function Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  {μ : Measure X} [IsProbabilityMeasure μ] {C : Mirror X} {D : Mirror Y}

theorem marginal [FirstCountableTopology Y] [LocallyCompactSpace Y] (S : Glue C μ) {F : Y × X → ℝ} (h : Factors (D.prod C) F) :
    Factors D (fun y => ∫ x, F (y,x) ∂μ) := by
  obtain ⟨A⟩ := h
  let B : Law := { X := X, μ := μ }
  let L := A.A.prod B
  let g := fun (y : Y) (x : X) (z : A.A.X) => A.f (y,x) z
  let f := fun (y : Y) (p : A.A.X × X) => S.half A.A (g y) p
  let J := fun (p : Y × (A.A.X × X)) (u : X) => A.f (p.1,S.fill p.2.2 u) p.2.1
  have hJ : Continuous (uncurry J) :=
    A.cont.comp ((continuous_fst.fst.prodMk
      (S.fill_cont.comp (continuous_fst.snd.snd.prodMk continuous_snd))).prodMk
        continuous_fst.snd.fst)
  have hc : Continuous (uncurry f) := by
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := μ) hJ isCompact_univ
  refine ⟨⟨L,f,hc,?_,?_⟩⟩
  · intro y y' hy p
    exact integral_congr_ae (ae_of_all _ fun u =>
      A.local_eq (y,S.fill p.2 u) (y',S.fill p.2 u) ⟨hy,C.refl _⟩ p.1)
  intro y
  have hg (v : Y) (x x' : X) (hx : C.rel x x') (z : A.A.X) : g v x z = g v x' z :=
    A.local_eq (v,x) (v,x') ⟨D.refl _,hx⟩ z
  have hi : Continuous (fun p : A.A.X × X => g y p.2 p.1 * g (D.θ y) (C.θ p.2) p.1) :=
    (A.cont.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)).mul
      (A.cont.comp ((continuous_const.prodMk (C.cont.comp continuous_snd)).prodMk
        continuous_fst))
  have he := (S.pairing A.A (g y) (g (D.θ y)) (hg y) (hg _)
    (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2
  exact (integral_congr_ae (ae_of_all _ (fun x => A.eq (y,x)))).trans he.symm

variable {K H : X → X → ℝ}
omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] in
theorem transpose (h : Factors (C.prod C) (uncurry K)) :
    Factors (C.prod C) (uncurry (flip K)) :=
  h.comp continuous_swap (fun _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)

theorem compose (S : Glue C μ) (h : Factors (C.prod C) (uncurry K))
    (k : Factors (C.prod C) (uncurry H)) :
    Factors (C.prod C) (uncurry (KS.Kernel.comp μ K H)) := by
  let E := (C.prod C).prod C
  have hh : Factors E (fun x => K x.1.1 x.2) :=
    h.comp (continuous_fst.fst.prodMk continuous_snd)
      (fun _ _ h => ⟨h.1.1,h.2⟩) (fun _ => rfl)
  have kk : Factors E (fun x => H x.2 x.1.2) :=
    k.comp (continuous_snd.prodMk continuous_fst.snd)
      (fun _ _ h => ⟨h.2,h.1.2⟩) (fun _ => rfl)
  exact marginal S (hh.mul kk)

theorem powers (S : Glue C μ) (h : Factors (C.prod C) (uncurry K))
    {n : ℕ} (hn : 0 < n) : Factors (C.prod C) (uncurry (KS.Kernel.power μ K n)) := by
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    rw [KS.Kernel.power_step hn]
    exact compose S ih h

end KS.RP.Factors
