module

public import UniqueCFT.Lattice.SignedPivot.Reading
public import UniqueCFT.Lattice.Report.Collar.Local
public import UniqueCFT.Entropy.Kosaki.ProductSigma
import IsingI.Auxiliary
import Mathlib.Tactic.Positivity

/-! The two local sigma-algebras may be restricted to fixed *open*
annuli. In particular, the inner reading avoids the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
open Report.Collar UniqueCFT.Transfer Entropy.Kosaki

variable {n : ℕ → ℕ} {x y z : ℝ}

def band (x y : ℝ) : Set (Point 2) := {u | x < ‖u‖ ∧ ‖u‖ < y}

lemma band_open (x y : ℝ) : IsOpen (band x y) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

@[instance_reducible]
def sigma (x y : ℝ) : MeasurableSpace Coupling.Space :=
  (localField (band x y)).comap Prod.fst

lemma sigma_le (x y : ℝ) : sigma x y ≤ (inferInstance : MeasurableSpace Coupling.Space) :=
  (MeasurableSpace.comap_mono (localField_le _)).trans measurable_fst.comap_le

variable {r b : ℕ → ℕ}

private theorem restricted (w : Realization ν p a μ) {K : CorrelationKernel}
    (hK : RepresentsSeparatedMoments μ K) (L : Probe x 1) (D : Probe 2 y)
    (hx : 1/2 < x) (hy : 2 < y) (hy' : y < 3)
    (hu : Physical a n 1) (hb : Physical a b y)
    {S T : ℕ → Finset Site}
    (ht : Report.Collar.Tracks (copies w) S T (L.read ν w.limit.1 n) (D.read ν w.limit.1 b)) :
    ∃ X Y, LocalSignal (m := (sigma (1/2) 1).prod (sigma 2 3)) (copies w) S T
      (L.read ν w.limit.1 n) (D.read ν w.limit.1 b) X Y := by
  have hl : {v : Sharp.Position | x < dist v 0 ∧ dist v 0 < 1} ⊆ band (1/2) 1 := by
    intro v hv
    simp only [Set.mem_ofPred_eq, dist_zero_right] at hv
    exact ⟨hx.trans hv.1, hv.2⟩
  have hd : {v : Sharp.Position | 2 < dist v 0 ∧ dist v 0 < y} ⊆ band 2 3 := by
    intro v hv
    simp only [Set.mem_ofPred_eq, dist_zero_right] at hv
    exact ⟨hv.1, hv.2.trans hy'⟩
  obtain ⟨X, hX, hX'⟩ := L.signal w hK hl zero_lt_one hu
  obtain ⟨Y, hY, hY'⟩ := D.signal w hK hd (by linarith : 0 < y) hb
  have hm : @Measurable PairSpace Coupling.Space ((sigma (1/2) 1).prod (sigma 2 3))
      (sigma (1/2) 1) Prod.fst := Measurable.of_comap_le le_sup_left
  have hn : @Measurable PairSpace Coupling.Space ((sigma (1/2) 1).prod (sigma 2 3))
      (sigma 2 3) Prod.snd := Measurable.of_comap_le le_sup_right
  have ha : MeasurePreserving Prod.fst (pairLaw μ) (law μ) := measurePreserving_fst
  have hc : MeasurePreserving Prod.snd (pairLaw μ) (law μ) := measurePreserving_snd
  exact ⟨X ∘ Prod.fst, Y ∘ Prod.snd, ht.support, hX.comp hm, hY.comp hn,
    ha.quasiMeasurePreserving.ae hX', hc.quasiMeasurePreserving.ae hY'⟩

abbrev bandSpace (μ : FieldLaw) (x y : ℝ) := lpMeas ℝ ℝ (sigma x y) 2 (law μ)

theorem density_in_bands (w : Realization ν p a μ) (hu : Physical a n 1) :
    ∃ v : Lp ℝ 2 (pairLaw μ), v ∈ productSpace (bandSpace μ (1/2) 1) (bandSpace μ 2 3) ∧
      Tendsto (remoteVector (copies w) (inner ∘ n) (outer ∘ n)) atTop (𝓝 v) := by
  have hv : Physical a (fun j => 2*n j) 2 := by simpa using hu.nsmul 2
  have hj : Physical a (fun j => 3*n j) 3 := by simpa using hu.nsmul 3
  have hw : ∀ᶠ j in atTop, box (3*n j) ⊆ box (3*n j) := Eventually.of_forall fun _ => le_rfl
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ w.limit
  obtain ⟨_, v, _, hl, _⟩ := exists_local_density w zero_lt_one (by norm_num : (1:ℝ)<2)
    (by norm_num : (2:ℝ)<3) hu hv hj hw
  refine ⟨v, ?_, hl.strong⟩
  obtain ⟨C, hc, hp⟩ := exists_prepared_narrow ν w.limit.1 zero_lt_one (by norm_num : (1:ℝ)<2)
    (by norm_num : (2:ℝ)<3) hu hv hj hw
  have hc' := zero_lt_one.trans_le hc
  have h : Windows p a (copies w) := windows_of_sample w.measure (w.windows Set.univ)
  unfold bandSpace
  rw [← lpMeas_prod (law μ) (law μ) (sigma_le _ _) (sigma_le _ _)]
  apply local_of_approximation (prod_sigma_mono (sigma_le _ _) (sigma_le _ _))
  intro δ hd
  let ε := (δ/3)^2 / (C + 4*C^2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨r, b, x', y', hx', hx'', hy', hy'', hr, hb, h'⟩ := hp ε he
  obtain ⟨L, D, _, ht, hu'⟩ :=
    h.tests w.limit hK ((by norm_num : (0:ℝ)<1/2).trans hx') hx'' (by norm_num : (0:ℝ)<2)
      hy' hu hv hr hb hc'.le he h'
  obtain ⟨X, Y, hsig⟩ := restricted w hK L D hx' hy' hy'' hu hb ht
  refine hsig.approximate (prod_sigma_mono (sigma_le _ _) (sigma_le _ _)) hl.strong hd ?_ hu'
  rw [show C * ε + 2*C*(C*ε+C*ε) = (C+4*C^2)*ε by ring]
  exact (mul_div_cancel₀ _ (by positivity : C+4*C^2 ≠ 0)).le

end UniqueCFT.SignedPivot
end
