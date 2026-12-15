import KSRefinement.SlabOscillation

/-!
# A verified route from the local transport hierarchy to the slab estimate

We only ask for the equations and uniform estimates on the real chart.
The exponential kernel comparison uses the fifth order after taking
the logarithm, without differentiating an error for the exact kernel.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

variable {h s δ b K D : ℝ} {J : ℕ} {E : Config N → ℝ} {u : ℕ → Config N → ℝ}

namespace WKB
variable {W V U : Config N}

namespace Fields
variable {P : Fields N}

variable {A : ℝ → Config N → ℝ} {Y : ℕ → ℝ → Config N → ℝ}

theorem Bounds.correction (H : P.Bounds V 4 D d (t/a) A Y)
    (w : Collar.Width d b r δ) (hg : 0 < G) (ha : 0 < a) (hd : 0 ≤ D)
    (ht : G*t ≤ 1) (hc : D*(t/a)^2 + 5*D*(G*t) ≤ δ) :
    Collar.Correction d b δ G a t (Slab.residualConstant 4 (loss D)) (6*D) V
      (P.correction 4 G a) (fun s W => rate 4 (G*a) A Y (s/a) W / a) := by
  have hs {s : ℝ} (hs : s ∈ Ioo 0 t) : s/a ∈ Ioo 0 (t/a) :=
    ⟨div_pos hs.1 ha,(div_lt_div_iff_of_pos_right ha).mpr hs.2⟩
  refine ⟨H.cont G a,H.zero G a,H.clock d hg ha,?_,?_,?_⟩
  · intro s h W hn
    rw [P.identity _ _ _ _ ha]
    have hL := H.estimates _ (hs h) W (w.mem hn)
    exact interior (H.phase.spatial _) (fun i hi => (H.coeff i hi).spatial _)
      hg ha (loss_nonneg hd) (hs h).1 (hs h).2.le ht
      (H.transport _ (hs h) W (w.mem hn)) (hL.localBounds hd (hs h).1 _ _) _
  · intro s h W hn e j
    rw [P.identity _ _ _ _ ha]
    have he : G*a*(s/a) = G*s := by field_simp; ring
    have hl : G*a*(s/a) ≤ 1 :=
      he.trans_le ((mul_le_mul_of_nonneg_left h.2.le hg.le).trans ht)
    have hh := (H.estimates _ (hs h) W (w.mem hn)).gradient (H.phase.spatial _)
      (fun i hi => (H.coeff i hi).spatial _) hd (mul_pos hg ha) (hs h).1 hl
      (Collar.normLog N d (G*a) (s/a)) e j
    rw [he,show ((4:ℕ):ℝ)+2 = 6 by norm_num] at hh
    exact hh
  intro s h W hn e Z hz
  exact (H.osc _ (hs h)).change ha hg hd h ht (by norm_num; exact hc)
    (w.mem hn) e Z (w.mem hz)

def kernel (d G a c : ℝ) (P : Config N → Fields N) : SlabKernel N :=
  Collar.terminalKernel d G (a*c) fun V => (P V).correction 4 G a

theorem test (h : LinkBox d) (w : Collar.Width d b r δ) (hg : 0 < G) (ha : 0 < a)
    (hd : 0 ≤ D) (hk : 0 ≤ K) (hK : Collar.Bounded b K)
    (ht : G*(a*c) ≤ 1) (hc : D*c^2 + 5*D*(G*(a*c)) ≤ δ)
    {P : Config N → Fields N} (H : ∀ V, ∃ A Y, (P V).Bounds V 4 D d c A Y) :
    SlabTest G a c r (Slab.residualConstant 4 (loss D))
      (Collar.price G K (6*D) δ) δ r (kernel d G a c P) := by
  refine Collar.slab h w hg (by positivity) hk hK ?_
  intro V
  obtain ⟨A,Y,hy⟩ := H V
  have he : a*c/a = c := by field_simp
  refine ⟨_,Bounds.correction (P := P V) (A := A) (Y := Y) ?_ w hg ha hd ht ?_⟩
  · rw [he]; exact hy
  · rwa [he]

theorem kernel_log (P : Config N → Fields N) (ha : 0 < a) (d G c : ℝ) (V W : Config N) :
    log (kernel d G a c P V W) = value 4 d (G*a) ((P V).action V) ((P V).coeff V) c W := by
  unfold kernel Collar.terminalKernel
  simp only [Real.log_exp,(P V).identity _ _ _ _ ha,show a*c/a = c by field_simp]

end Fields
end WKB
end KS.Microscopic
