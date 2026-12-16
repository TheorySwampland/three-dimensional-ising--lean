module

public import UniqueCFT.Lattice.Report.Projection.Probe
public import UniqueCFT.Lattice.Report.Lift.PairLimit
public import UniqueCFT.Lattice.Report.Insertion.Record
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The finite observation identity carried by a magnetic insertion.
This identity is pushed forward by the true reverse kernel. Only
large enough finite observation sets need to be tested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Radial Null
open QFTModel.Ising3D.QuantumFieldTheory Filter Entropy.Planar
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {A : Type} [Fintype A]

def Represents (μ : FieldLaw) (K : Kernel A) (a : A) (f : (Site → A) → ℝ) (F : Probe A) : Prop :=
  ∃ T : Finset Site, ∀ O, T ⊆ O → ∀ x,
    Lift.pair μ K a f O x = ∫ X, F x X * Lift.record K O x X ∂μ.toMeasure

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {u : Space P.menu.A} {Δ : ℝ} {K : Kernel P.menu.A} {mesh : ℕ → ℝ}
    {F : Probe P.menu.A} {S O : Finset Site} {U : Set (Point 2)}
    {f : (Site → P.menu.A) → ℝ} {r B : ℝ}

def Tower (μ : FieldLaw) (K : Kernel P.menu.A) (D : Step P n w a)
    (u : Space P.menu.A) (f : (Site → P.menu.A) → ℝ) : Prop :=
  ∀ O x, Lift.pair μ K a (D.reverse u f) O x =
    ∑ z : ↥(cells n O) → P.menu.A, Lift.pair μ K a f (cells n O) (Update.fill _ a z) *
      factor D u O x (Update.fill _ a z)

theorem represents_start {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)}
    (h : Mixed s W μ K) (a : P.menu.A) (hf : Reads S f) :
    Represents μ K a f (fun x _ => f x) := by
  refine ⟨S,fun O ho x => ?_⟩
  have he (J : Finset Site) (hj : O ⊆ J) :
      paired μ K a f O x J = f x * mass μ K O x := by
    rw [← h.average_indicator a O x hj]
    unfold paired Lift.average
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only
    by_cases hz : ∀ i ∈ O, Update.fill J a z i = x i
    · rw [hf _ _ (fun _ hi => hz _ (ho hi)),mul_left_comm]
    rw [Lift.indicator,ite_eq_right hz,mul_zero,mul_zero,mul_zero]
  rw [Lift.pair,integral_const_mul]
  exact ((tendsto_const_nhds (x := f x * mass μ K O x)).congr'
    ((eventually_subset_box O).mono fun m hm => (he _ hm).symm)).limUnder_eq

theorem Supported.product (hs : Supported U S F) (hL : Local K r) (μ : FieldLaw)
    (O : Finset Site) (x : Site → P.menu.A) :
    Integrable (fun X => F x X * Lift.record K O x X) μ.toMeasure := by
  obtain ⟨C,hC⟩ := hs.bounded
  have hh : RecordBound μ.toMeasure (localField U) (F x) :=
    ⟨(hs.localAt x).aestronglyMeasurable,C,.of_forall (hC x)⟩
  exact ((hh.mono (localField_le _)).mul (bounded_record hL μ O x)).integrable le_rfl

theorem Represents.step (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hsc : IsScaleCovariant μ Δ) (hL : Local K r)
    (hk : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X)
    (hr : Represents μ K a f F) (hs : Supported U S F) (ht : Tower μ K D u f) :
    Represents μ K a (D.reverse u f) (nextProbe D u K Δ S F) := by
  obtain ⟨T,hT⟩ := hr
  refine ⟨(T ∪ S).image (Response.Block.owner n),fun O ho x => ?_⟩
  have hO := owner_cover D ho
  have hS : S.image (Response.Block.owner n) ⊆ O :=
    (Finset.image_mono (Response.Block.owner n) Finset.subset_union_right).trans ho
  have hJ : T ⊆ cells n O := Finset.subset_union_left.trans hO
  let J := cells n O
  let g (X : TemperedField) :=
    reading K a J (fun z => F z X * factor D u O x z) X
  have hi (z : ↥J → P.menu.A) : Integrable (fun X =>
      Lift.record K J (Update.fill J a z) X *
        (F (Update.fill J a z) X * factor D u O x (Update.fill J a z))) μ.toMeasure := by
    simp only [← mul_assoc,mul_comm (Lift.record K J (Update.fill J a z) _)
      (F (Update.fill J a z) _)]
    exact (hs.product hL μ J (Update.fill J a z)).mul_const _
  have hg : Integrable g μ.toMeasure := integrable_finsetSum _ (fun z _ => hi z)
  have hu : Lift.pair μ K a (D.reverse u f) O x = ∫ X, g X ∂μ.toMeasure := by
    rw [ht O x]
    unfold g reading
    rw [integral_finsetSum _ (fun z _ => hi z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hT _ hJ,← integral_mul_const]
    exact integral_congr_ae (.of_forall fun X => by dsimp only [J]; ring)
  have hp := fine_preserving hsc D.positive
  have he := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hp.map_eq] at he
  rw [hu,he]
  apply integral_congr_ae
  filter_upwards [reading_factor hμ D u hk] with X hX
  unfold g J
  rw [numerator_factor D u K (hs.reads _) hS,hX]
  dsimp only [nextProbe]
  have hb : Lift.record K O x X =
      Lift.record K (O \ touched D S) x X * Lift.record K (touched D S) x X :=
    (Finset.prod_sdiff ((touched_le D S).trans hS)).symm
  rw [hb,← mul_assoc,mul_right_comm _ (Lift.record K (O \ touched D S) x X),
    div_mul_cancel₀ _ (positive K _ _ _).ne']

end UniqueCFT.Report.Projection
end
