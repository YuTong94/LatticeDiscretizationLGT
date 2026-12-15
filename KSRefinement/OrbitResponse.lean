import KSRefinement.OrbitUpdate

/-!
# The one-step response needed for the induction

On a short group only the zero change is used. On a full group the
difference in the current degree must be transported by the Gaussian
section. No statement about physical coefficients of higher rank,
nor color invariance of the as yet incomplete family, is assumed.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S T : Schedule} {A : Interaction S} {B : Interaction T}
  {μ ν p q : ℝ} {m k n : ℕ} {d e : Degree 5} {X : ℕ → Jets} {v : Jets}

def ResponseLaw (c : ℝ) (r : ℕ) : Prop :=
  ∀ {S : Schedule}, S.c = c → S.k = r → ∀ {A : Interaction S} (hA : A.Regular)
    {μ} (hp : 0 < μ) (hl : μ ≤ S.μ)
    {B : Interaction (S.withWeight hp hl)} (hB : B.Regular)
    {k m : ℕ}, 0 < k → k ≤ S.k → (m = 0 ∨ k = S.k) →
    ∀ d : Degree 5, ¬d.Gaussian →
    (∀ e, e.Earlier d → SameTensor Cover.radius S.μ μ (A.atRatio m e) (B.atRatio m e)) →
    ∀ v : Space Component d, B.atRatio m d = reweight Cover.radius hl d.k (A.atRatio m d) + v →
    (k = S.k ∨ v = 0) → ∀ x, LocalField x →
      Interaction.coefficient hB k m d x = Interaction.coefficient hA k m d x +
        form hp 0 Cover.radius d.k ((S.withWeight hp hl).transport d m v) (fun _ => x)

def GaussianLaw (c : ℝ) (r : ℕ) : Prop :=
  ∀ {S : Schedule}, S.c = c → S.k = r → ∀ {A : Interaction S} (hA : A.Regular),
    Interaction.Matched hA Trial.principal

variable {hA : A.Regular} {hp : 0 < μ} {hl : μ ≤ S.μ} {y : ℕ → Space Component d}
  {F : Interaction (S.withWeight hp hl)} {hF : F.Regular}

theorem rank_unique (h : e.rank = d.rank) : e = d := by
  have h₁ : ¬e.Earlier d := fun he => (Degree.rank_lt he).ne h
  have h₂ : ¬d.Earlier e := fun he => (Degree.rank_lt he).ne h.symm
  cases e
  cases d
  simp only [Degree.Earlier,Degree.mk.injEq] at h₁ h₂ ⊢
  omega

theorem fill_earlier (he : F.atRatio = fillOrbit A hl d y) (hr : e.rank ≤ d.rank) (m : ℕ) :
    ∀ a, a.Earlier e → SameTensor Cover.radius S.μ μ (A.atRatio m a) (F.atRatio m a) := by
  intro a ha
  have hne := ne_of_apply_ne Degree.rank ((Degree.rank_lt ha).trans_le hr).ne
  rw [he,fill_other _ _ _ hne]
  exact reweight_same Cover.radius hl _

theorem preserve_matched (hL : ResponseLaw S.c S.k)
    (H : PartialOrbit hA p d.rank) (he : F.atRatio = fillOrbit A hl d y)
    (hg : ¬e.Gaussian) (hr : e.rank < d.rank) :
    Interaction.Matched hF e := by
  intro k hk hk' m hm x hx
  have hne := ne_of_apply_ne Degree.rank hr.ne
  have h₀ (j) : F.atRatio j e = reweight Cover.radius hl e.k (A.atRatio j e) := by
    rw [he,fill_other _ _ _ hne]
  have hh := hL rfl rfl hA hp hl hF hk hk' hm e hg (fill_earlier he hr.le m) 0
    (by rw [h₀,add_zero]) (Or.inr rfl) x hx
  rw [hh,map_zero,map_zero,ContinuousMultilinearMap.zero_apply,add_zero,
    H.matched e hg hr k hk hk' m hm x hx,h₀]
  exact congrArg (fun f : Envelope.Form LogField e.k => f (fun _ => x))
    ((reweight_same Cover.radius hl (A.atRatio (m+k) e)).forms S.positive hp 0)

theorem fill_matched (hL : ResponseLaw S.c S.k)
    (H : PartialOrbit hA p d.rank) (h : Correction hA hp hl q d y)
    (he : F.atRatio = fillOrbit A hl d y) (hd : ¬d.Gaussian) :
    Interaction.Matched hF d := by
  intro k hk hk' m hm x hx
  have hv : k = S.k ∨ y m = 0 := hm.elim (fun h' => Or.inr (h' ▸ h.zero)) Or.inl
  have hh := hL rfl rfl hA hp hl hF hk hk' hm d hd (fill_earlier he le_rfl m)
    (y m) (by rw [he,fill_same]) hv x hx
  rw [hh,← h.response k hk hk' m hm x hx,he,fill_same,H.vacant (m+k)
    (Nat.add_pos_right m hk) d le_rfl,map_zero,zero_add]

theorem updated_matched (hL : ResponseLaw S.c S.k)
    (H : PartialOrbit hA p d.rank) (h : Correction hA hp hl q d y)
    (he : F.atRatio = fillOrbit A hl d y) (e : Degree 5) (hg : ¬e.Gaussian)
    (hr : e.rank < d.rank+1) : Interaction.Matched hF e := by
  rcases (Nat.le_of_lt_succ hr).eq_or_lt with hh|hh
  · obtain rfl := rank_unique hh
    exact fill_matched hL H h he hg
  exact preserve_matched hL H he hg hh

end KS.Block
