import KSRefinement.RatioOutput

/-!
# Partial solutions of the physical coefficient recurrence

At ratio zero all coefficients of the seed are fixed from the start.
Only positive ratios are filled one degree at a time. The initial
trajectory uses the prescribed Gaussian there, with all higher
coefficients zero.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S T : Schedule} {A : Interaction S} {B : Interaction T}
  {μ ν p q : ℝ} {m k n : ℕ} {d e : Degree 5} {X : ℕ → Jets} {v : Jets}

theorem MeshRate.add {E : Type} [NormedAddCommGroup E] {f g : ℕ → E}
    (h : MeshRate S p f) (k : MeshRate S p g) : MeshRate S p (fun i => f i + g i) := by
  obtain ⟨B,hb,h⟩ := h
  obtain ⟨C,hc,k⟩ := k
  refine ⟨B+C,add_nonneg hb hc,fun i j n => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (h i j n) (k i j n))

theorem MeshRate.seed {E : Type} [NormedAddCommGroup E] {f : ℕ → E}
    (h : ∀ i, 0 < i → f i = 0) (S : Schedule) (p : ℝ) : MeshRate S p f := by
  have hb (i) : ‖f i‖ ≤ ‖f 0‖ := by
    cases i with
    | zero => exact le_rfl
    | succ i => rw [h _ (Nat.succ_pos _),norm_zero]; exact norm_nonneg _
  refine ⟨‖f 0‖+‖f 0‖,by positivity,fun i j n => ?_⟩
  cases n with
  | zero =>
    rw [pow_zero,mul_one]
    exact (norm_sub_le ..).trans (add_le_add (hb _) (hb _))
  | succ n =>
    have ht := Nat.mul_pos S.steps (Nat.succ_pos n)
    rw [h _ (Nat.add_pos_right _ ht),h _ (Nat.add_pos_right _ ht),sub_self,norm_zero]
    positivity

structure InitialJets (S : Schedule) (v : Jets) : Prop where
  gaussian : v principal = S.quadratic 0
  canonical : ∀ d, Canonical (v d)
  invariant : ColorInvariant S.μ v

def initialOrbit (S : Schedule) (v : Jets) (m : ℕ) : Jets :=
  if m = 0 then v else S.quadraticOnly.atRatio m

theorem initial_higher (hm : 0 < m) (hd : ¬d.Gaussian) :
    initialOrbit S v m d = 0 := by
  rw [initialOrbit,ite_eq_right hm.ne',Schedule.quadratic_at S.quadraticOnly,ite_eq_right hd]

theorem InitialJets.orbit (h : InitialJets S v) (hp : S.Allows p) (hb : 1/8 ≤ p) :
    AxialOrbit S (initialOrbit S v) ∧ ∀ d, MeshRate S p (fun m => initialOrbit S v m d) := by
  have hg (m : ℕ) : initialOrbit S v m principal = S.quadratic m := by
    cases m with
    | zero => exact h.gaussian
    | succ m => exact S.axial_gaussian.gaussian (m+1)
  have hc (d) : MeshRate S p (fun m => initialOrbit S v m d) := by
    by_cases hd : d.Gaussian
    · rw [principal_of_gaussian d hd]
      simpa only [hg] using! hp.quadratic_rate
    exact MeshRate.seed (fun _ hm => initial_higher hm hd) S p
  refine ⟨⟨⟨hg,fun d => (hc d).bound hb⟩,?_,?_⟩,hc⟩
  · intro m d
    unfold initialOrbit
    split
    · exact h.canonical d
    exact S.axial_gaussian.canonical m d
  intro m
  unfold initialOrbit
  split
  · exact h.invariant
  exact S.axial_gaussian.invariant m

def Interaction.coefficient (hA : A.Regular) (k m : ℕ) (d : Degree 5) (x : LogField) :=
  (charts A hA k).stationaryAssignment.taylorForm m d (fun _ => x)

def Interaction.Matched (hA : A.Regular) (d : Degree 5) : Prop :=
  ∀ k, 0 < k → k ≤ S.k → ∀ m, m = 0 ∨ k = S.k → ∀ x, LocalField x →
    Interaction.coefficient hA k m d x =
      form S.positive 0 Cover.radius d.k (A.atRatio (m+k) d) (fun _ => x)

structure PartialOrbit (hA : A.Regular) (p : ℝ) (n : ℕ) : Prop where
  allows : S.Allows p
  room : 1/8 < p
  compared : A.ComparedAt p
  canonical : ∀ m d, Canonical (A.atRatio m d)
  invariant : ∀ m, ColorInvariant S.μ (A.atRatio m)
  vacant : ∀ m, 0 < m → ∀ d, n ≤ d.rank → A.atRatio m d = 0
  matched : ∀ d, ¬d.Gaussian → d.rank < n → Interaction.Matched hA d

theorem InitialJets.start (h : InitialJets S v) (hp : S.Allows p) (hb : 1/8 < p) :
    ∃ A : Interaction S, ∃ hA : A.Regular, A.atRatio 0 = v ∧ PartialOrbit hA p 3 := by
  obtain ⟨ho,hc⟩ := h.orbit hp hb.le
  obtain ⟨A,hA,he⟩ := orbit_iff.mp ho.toOrbit
  refine ⟨A,hA,by rw [he]; rfl,hp,hb,?_,?_,?_,?_,?_⟩
  · unfold Interaction.ComparedAt
    rw [he]
    exact hc
  · rw [he]
    exact ho.canonical
  · rw [he]
    exact ho.invariant
  · intro m hm d hd
    rw [he]
    apply initial_higher hm
    intro hg
    rw [principal_of_gaussian d hg] at hd
    exact (by decide : ¬3 ≤ principal.rank) hd
  intro d hd hl
  have := d.minDeg
  unfold Degree.rank at hl
  exact (hd (by unfold Degree.Gaussian; omega)).elim

end KS.Block
