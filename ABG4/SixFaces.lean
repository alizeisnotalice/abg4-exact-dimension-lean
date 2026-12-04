module

public import Harmonic.NestedExit
public import Mathlib.Tactic

@[expose] public section
namespace ABG4
open Set Harmonic MeasureTheory
namespace SixFaces

abbrev Face := Fin 3 × Bool

/-- True is the positive coordinate face, false the negative face. -/
def faceHeight (f : Face) (x : Ambient 3) : ℝ :=
  if f.2 then x.ofLp f.1 else -x.ofLp f.1

def inward (f : Face) : Set (Ambient 3) := {x | faceHeight f x < 1/2}

def cube : Set (Ambient 3) := ⋂ f, inward f

/-- Open double-sided full pyramid of the unit face, with lateral slope 2b=1/5. -/
def pyramid (f : Face) : Set (Ambient 3) :=
  {x | ∀ j : Fin 3, j ≠ f.1 →
    |faceHeight f x-1/2| < (1/5)*(1/2-|x.ofLp j|)}

theorem pyramid_subset_other_inward {f g : Face} (hne : f ≠ g) :
    pyramid f ⊆ inward g := by
  intro x hx
  change faceHeight g x < 1/2
  obtain ⟨i, σ⟩ := f
  obtain ⟨j, η⟩ := g
  by_cases hij : j = i
  · subst j
    obtain ⟨k,hki⟩ := exists_ne i
    have h := hx k hki
    have low : -(1/2:ℝ) < faceHeight (i,σ) x := by
      linarith only [(abs_lt.mp h).1, abs_nonneg (x.ofLp k)]
    cases σ <;> cases η <;> simp only [ne_eq, Prod.mk.injEq, not_true_eq_false] at hne <;>
      (simp [faceHeight] at low ⊢; linarith)
  · have h := hx j hij
    have hn := abs_nonneg (faceHeight (i,σ) x-1/2)
    have a : |x.ofLp j| < 1/2 := by linarith only [hn,h]
    obtain ⟨lo,hi⟩ := abs_lt.mp a
    cases η <;> simp [faceHeight] <;> linarith

/-- The cube with all six outward additions lies in each corresponding
isolated half-space domain. Each addition includes any original face points
through which the modification opens the cube. -/
theorem box_subset_isolated (additions : Face → Set (Ambient 3))
    (contained : ∀ f, additions f ⊆ pyramid f) (f : Face) :
    cube ∪ (⋃ g, additions g) ⊆ inward f ∪ additions f := by
  intro x hx
  rcases hx with h | h
  · exact Or.inl (mem_iInter.mp h f)
  · obtain ⟨g,hg⟩ := mem_iUnion.mp h
    by_cases e : g=f
    · subst g
      exact Or.inr hg
    · exact Or.inl (pyramid_subset_other_inward e (contained _ hg))

/-- A Brownian path that exits through the shared boundary patch also stops
there in the larger isolated domain. Only one-sided domination is needed. -/
theorem face_restriction_domination (additions : Face → Set (Ambient 3))
    (contained : ∀ f, additions f ⊆ pyramid f) (f : Face)
    (hBox : IsOpen (cube ∪ (⋃ g, additions g)))
    (hIso : IsOpen (inward f ∪ additions f))
    (finiteIso : ∀ x : Ambient 3, ∀ᵐ γ ∂euclideanWiener 3 x, exitTime (inward f ∪ additions f) γ ≠ ⊤)
    {A : Set (Ambient 3)} (hA : MeasurableSet A) (shared : A ⊆ (inward f ∪ additions f)ᶜ)
    (pole : Ambient 3) :
    (harmonicMeasure (cube ∪ (⋃ g, additions g)) pole).restrict A ≤
      (harmonicMeasure (inward f ∪ additions f) pole).restrict A :=
  harmonicMeasure_restrict_le_of_subset_compl pole hBox hIso
    (box_subset_isolated additions contained f) finiteIso hA shared

end SixFaces
end ABG4
