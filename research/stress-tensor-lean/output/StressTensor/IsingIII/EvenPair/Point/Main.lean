module

public import StressTensor.IsingIII.EvenPair.Point.Gram
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit
import IsingI.Auxiliary

/-! # The heated two-point vector

The two spatial windows may shrink independently with moving centers.
Their limit is continuous off the spatial diagonal and its vacuum
and Gram entries use the correlation kernel of the same field law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Point

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

variable {d : ℝ} {X Y : Plane.Place}

private theorem tendsto_dist_window (hd : 0 < d) (hne : X ≠ Y)
    {ι : Type*} {l : Filter ι} {x y w z : ι → Plane.Place} {i j k m : ι → ℕ}
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (hw : Tendsto w l (𝓝 X)) (hz : Tendsto z l (𝓝 Y))
    (hi : Tendsto i l atTop) (hj : Tendsto j l atTop)
    (hk : Tendsto k l atTop) (hm : Tendsto m l atTop) :
    Tendsto (fun a =>
      dist ((timeHeat R).T d (pair M hμ F (window (x a) (i a)) (window (y a) (j a))))
        ((timeHeat R).T d (pair M hμ F (window (w a) (k a)) (window (z a) (m a)))))
      l (𝓝 0) := by
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a _ hμ
  exact OPE.Buffered.Magnetic.dist_of_gram
    (tendsto_inner_window M hμ F hK hd hd hne hne hx hy hx hy hi hj hi hj)
    (tendsto_inner_window M hμ F hK hd hd hne hne hw hz hw hz hk hm hk hm)
    (tendsto_inner_window M hμ F hK hd hd hne hne hx hy hw hz hi hj hk hm)

theorem point_limit (hd : 0 < d) (hne : X ≠ Y) :
    Tendsto (fun n => (timeHeat R).T d (pair M hμ F (window X n) (window Y n)))
      atTop (𝓝 (point M hμ F d X Y)) := by
  apply CauchySeq.tendsto_limUnder
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  exact tendsto_dist_window M hμ F hd hne
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_fst tendsto_fst tendsto_snd tendsto_snd

/-- The graph hypotheses determine both multiplications uniquely. -/
theorem tendsto_point (hd : 0 < d) (hne : X ≠ Y) {x y : ℕ → GNS.space R}
    (hx : ∀ n, Plane.Product (F.limit hμ (window Y n))
      (M.identification hμ (GNS.vacuum R)) (M.identification hμ (x n)))
    (hy : ∀ n, Plane.Product (F.limit hμ (window X n))
      (M.identification hμ (x n)) (M.identification hμ (y n))) :
    Tendsto (fun n => (timeHeat R).T d (y n)) atTop (𝓝 (point M hμ F d X Y)) :=
  (point_limit M hμ F hd hne).congr fun n =>
    congrArg ((timeHeat R).T d) (pair_eq M hμ F (hx n) (hy n))

/-- Both centers and both window widths can vary along the same filter. -/
theorem tendsto_window (hd : 0 < d) (hne : X ≠ Y)
    {ι : Type*} {l : Filter ι} {x y : ι → Plane.Place} {i j : ι → ℕ}
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (hi : Tendsto i l atTop) (hj : Tendsto j l atTop) :
    Tendsto (fun k => (timeHeat R).T d (pair M hμ F (window (x k) (i k)) (window (y k) (j k))))
      l (𝓝 (point M hμ F d X Y)) := by
  have ht := tendsto_dist_window M hμ F hd hne (l := l ×ˢ (atTop : Filter ℕ))
    (hx.comp tendsto_fst) (hy.comp tendsto_fst) tendsto_const_nhds tendsto_const_nhds
    (hi.comp tendsto_fst) (hj.comp tendsto_fst) tendsto_snd tendsto_snd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp (ht.eventually_lt_const (half_pos hε))
  obtain ⟨n,hn,hn'⟩ := (hB.and
    (Metric.tendsto_nhds.mp (point_limit M hμ F hd hne) _ (half_pos hε))).exists
  filter_upwards [hA] with k hk
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hAB hk hn) hn').trans_eq (add_halves _))

theorem continuousOn_point (hd : 0 < d) :
    ContinuousOn (fun z : Plane.Place × Plane.Place => point M hμ F d z.1 z.2)
      {z | z.1 ≠ z.2} := by
  intro z hz
  let D : Set (Plane.Place × Plane.Place) := {p | p.1 ≠ p.2}
  let l := 𝓝[D] z
  have hx : Tendsto Prod.fst l (𝓝 z.1) :=
    (continuous_fst.tendsto z).mono_left nhdsWithin_le_nhds
  have hy : Tendsto Prod.snd l (𝓝 z.2) :=
    (continuous_snd.tendsto z).mono_left nhdsWithin_le_nhds
  have ht := tendsto_window M hμ F hd (show z.1 ≠ z.2 from hz) (l := l ×ˢ (atTop : Filter ℕ))
    (hx.comp tendsto_fst) (hy.comp tendsto_fst) tendsto_snd tendsto_snd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))
  filter_upwards [hA, self_mem_nhdsWithin] with w hw hw'
  have hlim := (point_limit M hμ F hd (show w.1 ≠ w.2 from hw')).dist
    (tendsto_const_nhds (x := point M hμ F d z.1 z.2))
  exact (le_of_tendsto hlim (hB.mono fun _ hn => (hAB hw hn).le)).trans_lt (half_lt_self hε)

variable {K : CorrelationKernel} (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

include hK

theorem vacuum_point (hd : 0 < d) (hne : X ≠ Y) :
    ⟪GNS.vacuum R, point M hμ F d X Y⟫_ℂ =
      (K 2 ![Plane.join 0 X, Plane.join 0 Y] : ℂ) :=
  tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) (point_limit M hμ F hd hne))
    (tendsto_vacuum_window M hμ F hK hd.le hne
      tendsto_const_nhds tendsto_const_nhds tendsto_id tendsto_id)

theorem inner_point {t : ℝ} {W Z : Plane.Place} (hd : 0 < d) (ht : 0 < t)
    (hxy : X ≠ Y) (hwz : W ≠ Z) :
    ⟪point M hμ F d X Y, point M hμ F t W Z⟫_ℂ = (K 4 (positions (d+t) X Y W Z) : ℂ) :=
  tendsto_nhds_unique ((point_limit M hμ F hd hxy).inner (𝕜 := ℂ) (point_limit M hμ F ht hwz))
    (tendsto_inner_window M hμ F hK hd ht hxy hwz
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      tendsto_id tendsto_id tendsto_id tendsto_id)

end StressTensor.IsingIII.EvenPair.Point
end
