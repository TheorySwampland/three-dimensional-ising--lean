module

public import StressTensor.Orbit.Edge
public import StressTensor.Orbit.Marginal

/-! The two slots of an integration variable can be placed in different
mirror images. A Wick matching of the resulting spin indices is a
multigraph of maximum degree two on the integration variables. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter UniqueCFT.Sampling QFTInfra.Foundation StressTensor.Separation

variable {n m k : ℕ} {β R L δ : ℝ}

/-- Each continuous integration variable supplies at most two spins. An
arbitrary translation per spin is allowed before checking the gaps. -/
structure Plan (n m : ℕ) where
  leg : Fin m ↪ PairLabel n
  mirror : Fin m → Fin 4
  shift : Config 2 m

namespace Plan

def vertex (p : Plan n m) (i : Fin m) : Fin n := (p.leg i).1

def loc (p : Plan n m) (x : Config 2 n) (i : Fin m) :=
  act (p.mirror i) (x (p.vertex i)) + p.shift i

variable (p : Plan n m)

theorem measurable_loc (i : Fin m) : Measurable (fun x => p.loc x i) :=
  (((continuous_act (p.mirror i)).comp (continuous_apply (p.vertex i))).add
    continuous_const).measurable

/-- A loop joins two separated images of one center. -/
def edge (δ β R : ℝ) (i j : Fin m) (x : Config 2 n) : ℝ :=
  if p.vertex i = p.vertex j then δ ^ (-β) else power β R (p.loc x j - p.loc x i)

theorem edge_measurable (δ β R : ℝ) (i j : Fin m) : Measurable (p.edge δ β R i j) := by
  by_cases he : p.vertex i = p.vertex j
  · unfold edge; simp only [he, ite_true]; exact measurable_const
  unfold edge; simp only [he, ite_false]
  exact (power_measurable _ _).comp ((p.measurable_loc j).sub (p.measurable_loc i))

theorem edge_nonneg (hδ : 0 < δ) (β R : ℝ) (i j : Fin m) (x : Config 2 n) :
    0 ≤ p.edge δ β R i j x := by
  unfold edge
  split
  · positivity
  exact power_nonneg _ _ _

def cost (δ β R L : ℝ) :=
  max (∫ _ : Point 2, (δ ^ (-β)) ^ 2 ∂localVolume L)
    (∫ x, power β R x ^ 2)

theorem edge_row (hβ : β < 3 / 2) (δ R L : ℝ) (i j : Fin m) (l : Fin n)
    (hl : l ∈ ({p.vertex i, p.vertex j} : Finset (Fin n))) (x : Config 2 n) :
    Integrable (fun t => p.edge δ β R i j (Function.update x l t) ^ 2) (localVolume L) ∧
    (∫ t, p.edge δ β R i j (Function.update x l t) ^ 2 ∂localVolume L) ≤ cost δ β R L := by
  by_cases he : p.vertex i = p.vertex j
  · simp only [edge, he, ite_true]
    exact ⟨integrable_const _, le_max_left _ _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · have h (t : Point 2) :
        p.edge δ β R i j (Function.update x (p.vertex i) t) =
          power β R (t - act (p.mirror i) (p.loc x j - p.shift i)) := by
      simp only [edge, ite_eq_right he, loc, Function.update_self, Function.update_of_ne (Ne.symm he)]
      rw [power_reverse, power_isometry]
    simp_rw [h]
    exact ⟨(row_bound hβ R L _).1, (row_bound hβ R L _).2.trans (le_max_right _ _)⟩
  have h (t : Point 2) :
      p.edge δ β R i j (Function.update x (p.vertex j) t) =
        power β R (t - act (p.mirror j) (p.loc x i - p.shift j)) := by
    simp only [edge, ite_eq_right he, loc, Function.update_self, Function.update_of_ne he]
    rw [power_isometry]
  simp_rw [h]
  exact ⟨(row_bound hβ R L _).1, (row_bound hβ R L _).2.trans (le_max_right _ _)⟩

variable (e : PairLabel k ≃ Fin m)

def vertices (l : Fin k) : Finset (Fin n) :=
  {p.vertex (e (l,0)), p.vertex (e (l,1))}

theorem degree (v : Fin n) : (Finset.univ.filter fun l => v ∈ p.vertices e l).card ≤ 2 := by
  let t := Finset.univ.filter fun l => v ∈ p.vertices e l
  have ht (l : t) : ∃ d : Fin 2, p.vertex (e (l.1,d)) = v := by
    have h := (Finset.mem_filter.mp l.2).2
    simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun hv => ⟨0,hv.symm⟩) (fun hv => ⟨1,hv.symm⟩)
  choose d hd using ht
  let f (l : t) := (p.leg (e (l.1, d l))).2
  have hf : Function.Injective f := by
    intro l r h
    have he : p.leg (e (l.1, d l)) = p.leg (e (r.1, d r)) :=
      Prod.ext ((hd l).trans (hd r).symm) h
    exact Subtype.ext (congrArg Prod.fst (e.injective (p.leg.injective he)))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem sections (hδ : 0 < δ) (hβ : β < 3 / 2) (R L : ℝ) :
    Sections (localVolume L) (cost δ β R L) (p.vertices e)
      (fun l => p.edge δ β R (e (l,0)) (e (l,1))) where
  measurable _ := p.edge_measurable _ _ _ _ _
  nonneg _ := p.edge_nonneg hδ _ _ _ _
  nonempty l := ⟨p.vertex (e (l,0)), Finset.mem_insert_self _ _⟩
  invariant l i hi x t := by
    simp only [vertices, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [edge, loc, Function.update_of_ne (Ne.symm hi.1), Function.update_of_ne (Ne.symm hi.2)]
  square l i hi := p.edge_row hβ _ _ _ _ _ _ hi

theorem integrable_matching (hδ : 0 < δ) (hβ : β < 3 / 2) (R L : ℝ) :
    Integrable (fun x => ∏ l, p.edge δ β R (e (l,0)) (e (l,1)) x)
      (configurationVolume L n) :=
  (p.sections e hδ hβ R L).integrable _ (p.degree e)

end Plan
end StressTensor.Orbit
end
