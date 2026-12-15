import KSRefinement.TransportTangent

/-!
# Evaluation of the prescribed quadratic tensor on tree coordinates

The evaluation works also on a field divided by its polynomial growth
weight. Each of the three scalar channels is restored before evaluating
its assigned energy.
-/
noncomputable section
namespace KS.SlabTime
open Finset Rooted Tile.ShellChart
open Cover (Site Edge Field Component)
open Fiber (Dir)
open scoped Classical
variable {N : ℕ} {c μ : ℝ} {p : ℕ}

def channelPair (F : Matrix₂) (a : Component → ℝ) (i : Dir) (x : List₂) :=
  if (x 0).2 = i ∧ (x 1).2 = i then
    F (x 0).1 (x 1).1 * (a (x 0) * a (x 1)) else 0

theorem channelPair_sum (hc : Short c) (hN : 0 < N) (a : Component → ℝ) (i : Dir)
    (ht : Cover.Tempered (Flat.channel a i)) :
    HasSum (channelPair (rooted N c 0) a i) (assigned N c 0 (Flat.channel a i)) := by
  refine ((pairAt_inj i).hasSum_iff ?_).mp ?_
  · intro x hx
    rw [channelPair,if_neg]
    intro h
    refine hx ⟨((x 0).1,(x 1).1),?_⟩
    funext j
    fin_cases j
    · exact Prod.ext rfl h.1.symm
    exact Prod.ext rfl h.2.symm
  refine (assigned_sum hc hN ht).congr_fun ?_
  intro b
  simp [Function.comp_apply,channelPair,pairAt,Flat.channel]

theorem channelPair_eq (F : Matrix₂) (a : Component → ℝ)
    (ha : ∀ e, Cover.onTree e.1 → a e = 0) (x : List₂) :
    (∑ i, channelPair F a i x) = scalar F (x 0) (x 1) * (a (x 0) * a (x 1)) := by
  rw [sum_eq_single (x 0).2]
  · by_cases h0 : Cover.onTree (x 0).1
    · simp [channelPair,ha _ h0]
    by_cases h1 : Cover.onTree (x 1).1
    · simp [channelPair,ha _ h1]
    by_cases he : (x 0).2 = (x 1).2
    · simp [channelPair,scalar,live,he,h0,h1]
    simp [channelPair,scalar,live,he,Ne.symm he]
  · intro i _ hi
    simp [channelPair,Ne.symm hi]
  simp

theorem probe_quadratic (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c)
    (a : Component → ℝ) (ha : ∀ e, Cover.onTree e.1 → a e = 0)
    (ht : ∀ i, Cover.Tempered (Flat.channel a i)) (x : Axial.LogField)
    (hx : ∀ e, Rooted.growth p Cover.radius e * x e = a e) :
    form hm p Cover.radius 2 (coefficient hc hN hm hg) (fun _ => x) =
      ∑ i, assigned N c 0 (Flat.channel a i) := by
  refine (form_sum hm p Cover.radius _ (fun _ => x)).unique
    ((hasSum_sum (s := univ) fun i _ => channelPair_sum hc hN a i (ht i)).congr_fun ?_)
  intro z
  simp only [channelPair_eq _ a ha,hx,coefficient_apply,encode,Fin.prod_univ_two]
  have hw := (Rooted.weight_pos μ (Rooted.radius Cover.radius) z).ne'
  field_simp
  ring

end KS.SlabTime

noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology Rooted Iteration Finset
open Cover (Edge Field Component Site Child)
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {c μ : ℝ} {k m i n : ℕ} {d : Degree 5}

theorem probe_independent {x : LogField} (hx : Independent x) (i : ℕ) :
    Independent (periodicProbe i x) := by
  intro e he
  apply hx (readEdge i e.1,e.2)
  rcases he with h|⟨h,h₂⟩|⟨h,h₁,h₂⟩
  · exact .inl h
  · exact .inr (.inl ⟨h,by simp [readEdge,signedSite,project,Cover.point,h₂]⟩)
  exact .inr (.inr ⟨h,by simp [readEdge,signedSite,project,Cover.point,h₁],
    by simp [readEdge,signedSite,project,Cover.point,h₂]⟩)

theorem quadratic_probe (S : Schedule) (m i : ℕ) {x : LogField} (hx : Independent x) :
    form S.positive 0 Cover.radius 2 (S.quadratic m) (fun _ => periodicProbe i x) =
      ∑ a, SlabTime.assigned (2^m) S.c 0 (channel (periodicProbe i x) a) :=
  SlabTime.probe_quadratic S.short (by positivity) S.positive S.G.decay _
    (probe_independent hx i) (fun a => Cover.tempered_of_bounded (probe_channel _ a))
    _ (fun _ => by simp [Rooted.growth])

end KS.Tile.ShellChart
