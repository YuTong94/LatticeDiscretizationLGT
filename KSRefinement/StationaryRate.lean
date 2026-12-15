import KSRefinement.CubicComparison

/-!
# A value comparison suffices for a weighted source estimate

Every required high derivative is already controlled on a common
neighborhood at each finite order. The radius can shrink when the
order increases, since the required order is chosen before the radius.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Axial Cover Trial Block Rooted Iteration Envelope Decay Smooth Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ} {s μ : ℝ}
  {Q : ShellChart A k} {Y : Q.Assignment} {a : KernelCost} {u : ℕ → ℝ} {v : Jets}

variable {p q : ℝ} {d : Degree 5}

def Assignment.ValueRate (Y : Q.Assignment) (p : ℝ) (l : ℕ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ u : ℕ → ℝ, Subexponential u ∧ ∀ i j n b x, ‖x‖ < R →
    ‖Y.approximant (i+S.k*n) l b x - Y.approximant (j+S.k*n) l b x‖ ≤
      u b * ((S.s:ℝ)^(-p))^n

theorem Assignment.ValueRate.derivative (h : Y.ValueRate p d.ell)
    (hb : ∀ n, ∃ s : ℝ, 0 < s ∧ ∃ v : ℕ → ℝ, Subexponential v ∧ PeriodicBounds Y n s v)
    (hq : 0 < q) (hl : q < p) : Y.PeriodicRate q d := by
  obtain ⟨R,hr,w,hw,h⟩ := h
  have hh : d.ell ∈ range 6 := mem_range.mpr (Nat.lt_succ_of_le d.loop_le)
  obtain ⟨_,hs,v,hv,hv'⟩ := cubic_comparison S d.k hq hl hr hw (E := fun _ => LogField)
    (fun b i => Y.approximant i d.ell b) (fun b i j n => h i j n b) (by
      intro k
      obtain ⟨s,hs,v,hv,hf⟩ := hb k
      exact ⟨s,hs,v,hv,fun b i => hf i d.ell hh b⟩)
  exact ⟨v,hv,fun i j n b => hv' b i j n 0 (by simpa using hs)⟩

theorem stationary_rate (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate)
    (h : Q.stationaryAssignment.TaylorDecay a)
    (hr : Q.stationaryAssignment.ValueRate p d.ell) (hq : 0 < q) (hl : q < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : ℝ, ∀ hm : μ < a.rate, μ < η →
      MeshRate S q (fun m => h.extract hm m d) := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,hb⟩ := Q.periodic_derivatives hA 14
  obtain ⟨t,ht,ht'⟩ := exists_between hl
  exact H.extracted_rate hs hu hb h (hr.derivative (d := d) (Q.periodic_derivatives hA)
    (hq.trans ht) ht') hq ht

theorem stationary_origin (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (d : Degree 5)
    (hr : Q.stationaryAssignment.ValueRate p d.ell) (hq : 0 < q) (hl : q < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : ℝ, ∀ hμ : 0 < μ, μ < η →
      ∃ w : ℕ → Jets, (∀ m e, Canonical (w m e)) ∧
        (∀ m, ColorInvariant μ (w m)) ∧
        (∀ m, Q.stationaryAssignment.Represents hμ m (w m)) ∧
        MeshRate S q (fun m => w m d) := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,hb⟩ := Q.periodic_derivatives hA 14
  obtain ⟨a,h⟩ := H.taylor_decay hs hu hb
  obtain ⟨η,hη,h'⟩ := Q.stationary_rate hA ha h (d := d) hr hq hl
  refine ⟨_,lt_min a.pos hη,fun μ hμ hm => ?_⟩
  obtain ⟨hm,hη⟩ := lt_min_iff.mp hm
  exact ⟨h.extract hm,h.canonical hm,
    fun m => H.represents_color hs hu hb (hc m) (h.represents hm hμ m),
    h.represents hm hμ,h' μ hm hη⟩

end KS.Tile.ShellChart
