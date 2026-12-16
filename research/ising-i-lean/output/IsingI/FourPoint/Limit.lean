module

public import IsingI.FourPoint.Basic
public import IsingI.FourPoint.Finite
public import NonGaussianQFT.Grid.LimitBox
import NonzeroQFT.FreeTupleMoment

/-! Passage to infinite volume with fixed labels and a fixed finite visit
window. Only spin moments enter the limit. -/

@[expose] public section
noncomputable section
namespace IsingI.FourPoint

open Filter ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent
open scoped Topology

theorem box_corr (r : ℕ) (x y : ↥(box r)) :
    (Grid.graph (box r)).corr Finset.univ x y = Grid.G (box r) x.val y.val :=
  (Grid.G_of_mem x.property y.property).symm

theorem box_four (r : ℕ) (z : Fin 4 → Site) (hz : ∀ i, z i ∈ box r) :
    (Grid.graph (box r)).Z Finset.univ
      (pair ⟨z 0, hz 0⟩ ⟨z 1, hz 1⟩ + pair ⟨z 2, hz 2⟩ ⟨z 3, hz 3⟩) /
      (Grid.graph (box r)).Z Finset.univ 0 =
      boxExpectation r criticalBeta .free (fun σ => ∏ i, localSpin .free σ (z i)) := by
  rw [Graph.Z_pair_pair_div_eq_expectation]
  apply Grid.graph_box_expectation
  intro σ
  simp [FiniteSpin.monomial_add, monomial_single, localSpin, FiniteSpin.sign,
    Fin.prod_univ_four, hz]

private theorem box_bubble (r : ℕ) (z : Fin 4 → Site) (hz : ∀ i, z i ∈ box r)
    (S : Finset Site) (hS : S ⊆ box r) (w : Site → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * arms (Grid.G (box r)) (z 0) (z 1) (z 2) (z 3) x) ^ 2 ≤
      (3 / 2) * ((pairing (Grid.G (box r)) (z 0) (z 1) (z 2) (z 3) -
        boxExpectation r criticalBeta .free (fun σ => ∏ i, localSpin .free σ (z i))) / 2) *
      bubbleForm (Grid.G (box r)) S w (z 0) (z 1) (z 2) (z 3) := by
  let ι : ↥S ↪ ↥(box r) := ⟨fun x => ⟨x.val, hS x.property⟩, fun _ _ he =>
    Subtype.ext (congrArg (fun e : ↥(box r) => e.val) he)⟩
  have hi (x : ↥S) : (ι x).val = x.val := rfl
  have hw' (x : ↥(box r)) (hx : x ∈ Finset.univ.map ι) : 0 ≤ w x.val := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact hw y.val y.property
  have hb := finite_bubble (Grid.graph (box r)) (w := fun x => w x.val)
    (Finset.mem_univ ⟨z 0, hz 0⟩) (Finset.mem_univ ⟨z 1, hz 1⟩)
    (Finset.mem_univ ⟨z 2, hz 2⟩) (Finset.mem_univ ⟨z 3, hz 3⟩)
    (Finset.subset_univ _) hw'
  simpa only [joint, arms, bubbleForm, pairing, orders, Finset.sum_map, hi,
    box_corr, box_four r z hz, ← Finset.sum_coe_sort S] using hb

theorem tendsto_pairing {K : ℕ → Site → Site → ℝ} {G : Site → Site → ℝ}
    (h : ∀ x y, Tendsto (fun r => K r x y) atTop (𝓝 (G x y))) (a b c d : Site) :
    Tendsto (fun r => pairing (K r) a b c d) atTop (𝓝 (pairing G a b c d)) :=
  (((h a b).mul (h c d)).add ((h a c).mul (h b d))).add ((h a d).mul (h b c))

private theorem tendsto_form (ν : CriticalState) (S : Finset Site) (w : Site → ℝ)
    (a b c d : Site) :
    Tendsto (fun r => bubbleForm (Grid.G (box r)) S w a b c d) atTop
      (𝓝 (bubbleForm (fun x y => spinCorrelation ν (y - x)) S w a b c d)) := by
  apply tendsto_finsetSum
  intro x _
  apply tendsto_finsetSum
  intro y _
  have h := Grid.tendsto_G_box ν
  have ho (i j : Site) :
      Tendsto (fun r => orders (Grid.G (box r)) x y i j) atTop
        (𝓝 (orders (fun u v => spinCorrelation ν (v - u)) x y i j)) :=
    ((h i x).mul (h j y)).add ((h i y).mul (h j x))
  exact (((h x y).pow 2).mul (tendsto_pairing ho a b c d)).const_mul _

/-- Equation (4) in the infinite critical free state. All four lattice
sites and the finite nonnegative visit weights are arbitrary. -/
theorem lattice_weighted (ν : CriticalState) (z : Fin 4 → Site)
    (S : Finset Site) (w : Site → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * arms (fun i j => spinCorrelation ν (j - i))
      (z 0) (z 1) (z 2) (z 3) x) ^ 2 ≤
      (3 / 2) * (spinDeficit ν z / 2) *
        bubbleForm (fun i j => spinCorrelation ν (j - i)) S w (z 0) (z 1) (z 2) (z 3) := by
  have h := Grid.tendsto_G_box ν
  have ha := tendsto_finsetSum S fun x _ =>
    ((((h (z 0) x).mul (h (z 1) x)).mul (h (z 2) x)).mul (h (z 3) x)).const_mul (w x)
  have hd := (tendsto_pairing h (z 0) (z 1) (z 2) (z 3)).sub
    (ν.property.tendsto_boxTupleMoment z)
  refine le_of_tendsto_of_tendsto (ha.pow 2)
    (((hd.div_const 2).const_mul (3 / 2)).mul (tendsto_form ν S w (z 0) (z 1) (z 2) (z 3))) ?_
  filter_upwards [eventually_subset_box S, eventually_subset_box (Finset.univ.image z)]
    with r hr hz
  exact box_bubble r z (fun i => hz (Finset.mem_image_of_mem z (Finset.mem_univ i))) S hr w hw

end IsingI.FourPoint
end
