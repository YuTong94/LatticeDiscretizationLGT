import KSRefinement.WilsonDistance

/-!
# Persistence of physical link and first-difference bounds in temporal gauge
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}

theorem Evolves.link_moves (h : Evolves V ((N:ℝ)^2) a) (ht : t ∈ Icc a b)
    (x : Vertex N) (i : Fin 2) :
    Moves (fun u => V u x i) (wind (V t) i x) (mesh N) (Icc a b) t :=
  ((h t ht.1).link_deriv x i).mono Icc_subset_Ici_self

theorem Evolves.stay_short (h : Evolves V ((N:ℝ)^2) a) (hab : a ≤ b)
    (h₀ : ShortLinks (V a) A) (he : ∀ t ∈ Icc a b, Second (V t) (curv (V t)) K L J) :
    ShortLinks (V b) (A+L*(b-a)) := by
  intro y k
  have hb := link_displacement (q := fun t => V t y k) (w := fun t => wind (V t) k y)
    hab (mesh_pos N).le (fun _ ht => h.link_moves ht y k)
    (fun t ht => (norm_le_pi_norm _ y).trans ((he t ht).wind k).size)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V a y k : Quat) _).trans ?_
  exact (add_le_add hb (h₀ y k)).trans_eq (by ring)

theorem Evolves.stay_regular (h : Evolves V ((N:ℝ)^2) a) (hab : a ≤ b)
    (h₀ : LinkSlope (V a) B) (hu : ∀ t ∈ Icc a b, ShortLinks (V t) A)
    (he : ∀ t ∈ Icc a b, Second (V t) (curv (V t)) K L J) :
    LinkSlope (V b) (B+(J+2*K*L+2*A*L)*(b-a)) := by
  intro y k l
  have hh := link_distance (p := fun t => V t y k) (q := fun t => V t (y+axis l) k)
    (v := fun t => wind (V t) k y) (w := fun t => wind (V t) k (y+axis l))
    hab (mesh_pos N).le (fun _ ht => h.link_moves ht _ _) (fun _ ht => h.link_moves ht _ _)
    (fun _ _ => wind_skew ..)
    (fun t ht => ((he t ht).wind k).difference (hu t ht) y l)
  exact hh.trans ((add_le_add (h₀ y k l) le_rfl).trans_eq (by ring))

def spanSize (A L T : ℝ) := A+L*T
def spanSlope (K L J A B T : ℝ) := B+(J+2*K*L+2*spanSize A L T*L)*T

theorem Evolves.short_window (h : Evolves V ((N:ℝ)^2) a) (ht : t ∈ Icc a b)
    (h₀ : ShortLinks (V a) A) (he : ∀ s ∈ Icc a b, Second (V s) (curv (V s)) K L J) :
    ShortLinks (V t) (spanSize A L (b-a)) := by
  have hh := h.stay_short ht.1 h₀ (fun s hs => he s ⟨hs.1,hs.2.trans ht.2⟩)
  intro y k
  exact (hh y k).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
      (he t ht).base.nonneg')) (mesh_pos _).le)

theorem Evolves.window (h : Evolves V ((N:ℝ)^2) a) (ht : t ∈ Icc a b)
    (h₀ : ShortLinks (V a) A) (h₁ : LinkSlope (V a) B)
    (he : ∀ s ∈ Icc a b, Second (V s) (curv (V s)) K L J) :
    ShortLinks (V t) (spanSize A L (b-a)) ∧ LinkSlope (V t) (spanSlope K L J A B (b-a)) := by
  have hshort := h.short_window ht h₀ he
  refine ⟨hshort,?_⟩
  have hh := h.stay_regular ht.1 h₁
    (fun s hs => h.short_window ⟨hs.1,hs.2.trans ht.2⟩ h₀ he)
    (fun s hs => he s ⟨hs.1,hs.2.trans ht.2⟩)
  have hk := (he t ht).base.nonneg
  have hl := (he t ht).base.nonneg'
  have hj := ((he t ht).slope 0).nonneg'
  have hs := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hshort 0 0)) (mesh_pos _)
  have hp : 0 ≤ J+2*K*L+2*spanSize A L (b-a)*L := by positivity
  intro y k l
  exact (hh y k l).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hp)) (sq_nonneg _))

end KS.WilsonHeat
