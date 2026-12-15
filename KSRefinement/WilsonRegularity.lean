import KSRefinement.WilsonPhysicalTime

/-!
# Estimates for a fixed gauge of a physical trajectory up to any final time

The gauge used to bound the initial curvature and the gauge in which
short links are supplied at a later time can be chosen independently.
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
variable {n : ℕ} (M : Model N)

structure RegularLinks (U : Config N) (K L J A B : ℝ) : Prop where
  curvature : Second U (curv U) K L J
  short_links : ShortLinks U A
  first : LinkSlope U B

theorem Evolves.regularity (h : Evolves V ((N:ℝ)^2) a)
    (hK : K ≤ (N:ℝ)^2) (h₀ : ‖curv (V a)‖ ≤ K)
    (hs : short (46*K) r) (ht : a+2*r ≤ t)
    (hA : ShortLinks (V t) A) (hB : LinkSlope (V t) B) (hu : u ∈ Icc t b) :
    let L := firstCost K r
    let J := secondCost K L r
    RegularLinks (V u) K L J (spanSize A L (b-t)) (spanSlope K L J A B (b-t)) := by
  have hat : a ≤ t := by linarith [hs.1]
  have he := (h.after hat).window hu hA hB
    (fun _ hv => h.smooth hK h₀ hs (ht.trans hv.1))
  exact ⟨h.smooth hK h₀ hs (ht.trans hu.1),he.1,he.2⟩

theorem physical_regularity (U : Config (N*2^n)) (g₀ g : Gauge (N*2^n))
    (ha : 0 ≤ a) (hK : K ≤ ((N*2^n:ℕ):ℝ)^2)
    (h₀ : ‖curv (gauge g₀ (physical M n U a))‖ ≤ K)
    (hs : short (46*K) r) (ht : a+2*r ≤ t)
    (hA : ShortLinks (gauge g (physical M n U t)) A)
    (hB : LinkSlope (gauge g (physical M n U t)) B) (hu : u ∈ Icc t b) :
    let L := firstCost K r
    let J := secondCost K L r
    RegularLinks (gauge g (physical M n U u)) K L J (spanSize A L (b-t))
      (spanSlope K L J A B (b-t)) := by
  have hp : 0 ≤ t := by linarith [hs.1]
  rw [curv_norm_gauge] at h₀
  rw [← physical_gauge M U g hp] at hA hB
  rw [← physical_gauge M U g (hp.trans hu.1)]
  exact ((physical_motion M (gauge g U)).after ha).regularity hK
    (by rw [physical_gauge M U g ha,curv_norm_gauge]; exact h₀) hs ht hA hB hu

end KS.WilsonHeat
