module

public import UniqueCFT.Lattice.Report.Collar.Limit
public import UniqueCFT.Lattice.Report.Collar.Localization
public import UniqueCFT.Lattice.Transfer.Realization
import IsingI.Auxiliary

/-! A microscopic density limit is measured by the two open limiting
regions alone. Even within a coupled realization no hidden spin variables
or boundary values enter the limiting density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

open MeasureTheory Sharp UniqueCFT.Transfer Coupling
open Entropy.Transfer (pair DensityLimit)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {U V J r b : ℕ → ℕ} {W : ℕ → Finset Site}
    {x y z x' y' C ε : ℝ}

def inside (x : ℝ) := {w : Position | dist w 0 < x}

def outside (y : ℝ) := {w : Position | y < dist w 0}

/-- Local fields of the first and second samples, respectively. -/
@[instance_reducible]
def localPair (x y : ℝ) : MeasurableSpace PairSpace :=
  (localField (inside x)).comap (fun ω => ω.1.1) ⊔
    (localField (outside y)).comap (fun ω => ω.2.1)

lemma localPair_le (x y : ℝ) :
    localPair x y ≤ (inferInstance : MeasurableSpace PairSpace) :=
  sup_le ((MeasurableSpace.comap_mono (localField_le _)).trans
    (measurable_fst.comp measurable_fst).comap_le)
    ((MeasurableSpace.comap_mono (localField_le _)).trans
      (measurable_fst.comp measurable_snd).comap_le)

theorem Probe.signal (u : Probe x y) (w : Realization ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    {T : Set Position} (ht : {v : Position | x < dist v 0 ∧ dist v 0 < y} ⊆ T)
    {R : ℕ → ℕ} (hy : 0 < y) (hR : Physical a R y) :
    ∃ Y : Coupling.Space → EuclideanSpace ℝ ↥u.labels,
      Measurable[(localField T).comap Prod.fst] Y ∧
      ∀ᵐ ω ∂law μ, Tendsto (fun n => u.read ν w.limit.1 R n (w.spin n ω)) atTop (𝓝 (Y ω)) := by
  choose f hf hf' using fun k : ↥u.labels => w.windows T u.width u.positive
    u.reciprocal k.val ((u.interior k).trans ht)
  have hm : 0 < (u.dose : ℝ) := Nat.cast_pos.mpr u.dose_pos
  have hr : Tendsto (fun n => a n * ((R n : ℝ) / u.dose)) atTop (𝓝 (y / u.dose)) := by
    simp only [← mul_div_assoc]
    exact (show Tendsto _ atTop _ from hR).div_const _
  refine ⟨limitSignal K (y/u.dose) (fun _ => u.width^3) f, ?_,
    tile_signal_tendsto w.limit hK u.positive (div_pos hy hm) hr hf'⟩
  let _ : MeasurableSpace Coupling.Space := (localField T).comap Prod.fst
  exact measurable_limitSignal _ _ _ hf

def copies (w : Realization ν p a μ) := independentCopies w.measure

theorem probes_local (w : Realization ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (L : Probe x' x) (D : Probe y y') (hx : 0 < x) (hy' : 0 < y')
    (hu : Physical a U x) (hb : Physical a b y')
    {S T : ℕ → Finset Site}
    (ht : Tracks (copies w) S T (L.read ν w.limit.1 U) (D.read ν w.limit.1 b)) :
    ∃ X Y, LocalSignal (m := localPair x y) (copies w) S T
      (L.read ν w.limit.1 U) (D.read ν w.limit.1 b) X Y := by
  obtain ⟨X, hX, hX'⟩ := L.signal w hK (T := inside x) (fun _ h => h.2) hx hu
  obtain ⟨Y, hY, hY'⟩ := D.signal w hK (T := outside y) (fun _ h => h.1) hy' hb
  have hm : @Measurable PairSpace Coupling.Space (localPair x y)
      ((localField (inside x)).comap Prod.fst) Prod.fst := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_comp]
    exact le_sup_left
  have hn : @Measurable PairSpace Coupling.Space (localPair x y)
      ((localField (outside y)).comap Prod.fst) Prod.snd := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_comp]
    exact le_sup_right
  have ha : MeasurePreserving Prod.fst (pairLaw μ) (law μ) := measurePreserving_fst
  have hc : MeasurePreserving Prod.snd (pairLaw μ) (law μ) := measurePreserving_snd
  exact ⟨X ∘ Prod.fst, Y ∘ Prod.snd, ht.support, hX.comp hm, hY.comp hn,
    ha.quasiMeasurePreserving.ae hX', hc.quasiMeasurePreserving.ae hY'⟩

theorem density_local (w : Realization ν p a μ)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hu : Physical a U x) (hv : Physical a V y) (hj : Physical a J z)
    (hw : ∀ᶠ n in atTop, box (J n) ⊆ W n)
    {v : Lp ℝ 2 (pairLaw μ)}
    (hl : Tendsto (remoteVector (copies w) (fun n => box (U n))
      (fun n => W n \ box (V n))) atTop (𝓝 v)) :
    v ∈ lpMeas ℝ ℝ (localPair x y) 2 (pairLaw μ) := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ w.limit
  obtain ⟨C, hc, hp⟩ := exists_prepared ν w.limit.1 hx hy hz hu hv hj hw
  have hc' := zero_lt_one.trans_le hc
  have h : Windows p a (copies w) := windows_of_sample w.measure (w.windows Set.univ)
  apply local_of_approximation (localPair_le x y)
  intro δ hd
  let ε := (δ/3)^2 / (C + 4*C^2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨r, b, x', y', hx', hx'', hy', hr, hb, h'⟩ := hp ε he
  obtain ⟨L, D, _, ht, hu'⟩ :=
    h.tests w.limit hK hx' hx'' (hx.trans hy) hy' hu hv hr hb hc'.le he h'
  obtain ⟨X, Y, hsig⟩ := probes_local w hK L D hx (hx.trans (hy.trans hy')) hu hb ht
  refine hsig.approximate (localPair_le x y) hl hd ?_ hu'
  rw [show C * ε + 2*C*(C*ε+C*ε) = (C+4*C^2)*ε by ring]
  exact (mul_div_cancel₀ _ (by positivity : C+4*C^2 ≠ 0)).le

theorem exists_local_density (w : Realization ν p a μ)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hu : Physical a U x) (hv : Physical a V y) (hj : Physical a J z)
    (hw : ∀ᶠ n in atTop, box (J n) ⊆ W n) :
    ∃ (C : ℝ) (v : Lp ℝ 2 (pairLaw μ)), 1 ≤ C ∧
      DensityLimit ((copies w).draw ν (fun n => box (U n)) (fun n => W n \ box (V n))) C v ∧
        v ∈ lpMeas ℝ ℝ (localPair x y) 2 (pairLaw μ) := by
  have h : Windows p a (copies w) := windows_of_sample w.measure (w.windows Set.univ)
  obtain ⟨C, v, hc, hl⟩ := h.allRadii w.limit hx hy hz hu hv hj hw
  exact ⟨C, v, hc, hl, density_local w hx hy hz hu hv hj hw hl.strong⟩

end UniqueCFT.Report.Collar
end
