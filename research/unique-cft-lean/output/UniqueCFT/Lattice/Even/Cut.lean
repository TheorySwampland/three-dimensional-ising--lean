module

public import UniqueCFT.Lattice.Even.PacketIncrement

/-! A coordinate cut turns a change of the separation between two
subconfigurations into a simultaneous translation of two packets.
Integer depth steps correspond to even relative displacements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (reflectSite reflectSite_apply translationSite)
open scoped Topology

variable {ι : Type} (S : ι → Prop) [DecidablePred S]

/-- Translate every site on the upper side of the cut by the same integer. -/
def cutShift (d : Fin 3) (h : ℤ) (z : ι → Site) : ι → Site :=
  fun i => if S i then z i else z i + Pi.single d h

omit [DecidablePred S] in
private def leftSites (d : Fin 3) (q : ℤ) (k : ℕ) (z : ι → Site) (i : {i // S i}) : Site :=
  reflectSite d (z i.val - Pi.single d q) - Pi.single d (k : ℤ)

omit [DecidablePred S] in
private def rightSites (d : Fin 3) (q : ℤ) (k : ℕ) (z : ι → Site) (i : {i // ¬ S i}) : Site :=
  z i.val - Pi.single d q - Pi.single d (k : ℤ)

private theorem packetPair_cut (d : Fin 3) (q : ℤ) (k m : ℕ) (z : ι → Site) :
    cutShift S d (2 * ((m : ℤ) - k)) z ∘ Equiv.sumCompl S =
      fun i => packetPair d (leftSites S d q k z) (rightSites S d q k z) m m i +
        Pi.single d (q - k + m : ℤ) := by
  funext i r
  rcases i with i | i <;> by_cases hr : r = d
  all_goals simp [cutShift, i.property, packetPair, leftSites, rightSites, reflectSite_apply, hr]
  all_goals omega

private theorem density_cut [Fintype ι] (ν : CriticalState) (p : NormalizationTest)
    (a : ℝ) (d : Fin 3) (q : ℤ) (k m : ℕ) (z : ι → Site) :
    indexedDensity ν p a (cutShift S d (2 * ((m : ℤ) - k)) z) =
      indexedDensity ν p a
        (packetPair d (leftSites S d q k z) (rightSites S d q k z) m m) := by
  rw [← indexedDensity_equiv ν p a _ (Equiv.sumCompl S), packetPair_cut, indexedDensity_translate]

variable {mesh : ℕ → ℝ} {r : ℝ} {x : ι → Point 2} {z : ℕ → ι → Site}

theorem tendsto_lattice_single {u : ℕ → ℤ} {t : ℝ}
    (ht : Tendsto (fun n => mesh n * (u n : ℝ)) atTop (𝓝 t)) (d : Fin 3) :
    Tendsto (fun n => latticePoint (mesh n) (Pi.single d (u n))) atTop
      (𝓝 (Pi.single d t)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases hi : i = d
  · simpa only [hi, latticePoint, Pi.single_eq_same] using ht
  · simp only [latticePoint, Pi.single_eq_of_ne hi, Int.cast_zero, mul_zero, tendsto_const_nhds]

private theorem tendsto_cut_position (hm : IsVanishingMesh mesh) (d : Fin 3) (t : ℝ) :
    Tendsto (fun n => latticePoint (mesh n) (Pi.single d ⌊t / mesh n⌋)) atTop
      (𝓝 (Pi.single d t)) := by
  refine (TwoPoint.tendsto_round hm (x := Pi.single d t) tendsto_const_nhds).congr'
    (Eventually.of_forall fun n => ?_)
  congr 1
  funext i
  by_cases hi : i = d <;> simp [translationSite, hi]

private theorem tendsto_site_sub {u v : ℕ → Site} {x y : Point 2}
    (hu : Tendsto (fun n => latticePoint (mesh n) (u n)) atTop (𝓝 x))
    (hv : Tendsto (fun n => latticePoint (mesh n) (v n)) atTop (𝓝 y)) :
    Tendsto (fun n => latticePoint (mesh n) (u n - v n)) atTop (𝓝 (x - y)) := by
  refine (hu.sub hv).congr' (Eventually.of_forall fun n => ?_)
  ext i
  simp only [latticePoint, Pi.sub_apply, Int.cast_sub, mul_sub]

/-- Move the upper packet by an even number of lattice spacings, small
in physical coordinates. The two sides need only be separated in the
limiting configuration. Neither packet is required to be nonempty. -/
theorem tendsto_cut_difference [Fintype ι]
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {K : CorrelationKernel}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    {d : Fin 3} {t : ℝ} (hx : Function.Injective x) (hr : 0 < r)
    (hl : ∀ i, S i → x i d < t - r) (hu : ∀ i, ¬ S i → t + r < x i d)
    (hz : ∀ i, Tendsto (fun n => latticePoint (mesh n) (z n i)) atTop (𝓝 (x i)))
    {w : ℕ → ℤ} (hw : Tendsto (fun n => mesh n * (w n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => indexedDensity ν p (mesh n) (z n) -
      indexedDensity ν p (mesh n) (cutShift S d (2 * w n) (z n))) atTop (𝓝 0) := by
  let q (n : ℕ) := ⌊t / mesh n⌋
  let k (n : ℕ) := ⌊r / mesh n⌋₊
  let m (n : ℕ) := ((k n : ℤ) + w n).toNat
  have hq := tendsto_cut_position hμ.1 d t
  have hk : Tendsto (fun n => mesh n * k n) atTop (𝓝 r) :=
    tendsto_floor_distance hμ.1 hr tendsto_const_nhds
  have hkd := tendsto_lattice_single (u := fun n => (k n : ℤ))
    (mesh := mesh) (t := r) (by simpa only [Int.cast_natCast] using hk) d
  have hm' : Tendsto (fun n => mesh n * (((k n : ℤ) + w n : ℤ) : ℝ)) atTop (𝓝 r) := by
    simpa only [Int.cast_add, Int.cast_natCast, mul_add, add_zero] using hk.add hw
  have hpos : ∀ᶠ n in atTop, (m n : ℤ) = (k n : ℤ) + w n := by
    filter_upwards [hm'.eventually_const_lt hr] with n hn
    have he := pos_of_mul_pos_right hn (hμ.1.1 n).le
    exact Int.toNat_of_nonneg (by exact_mod_cast he.le)
  have hm : Tendsto (fun n => mesh n * m n) atTop (𝓝 r) := by
    refine hm'.congr' (hpos.mono fun n he => ?_)
    simp only [← he, Int.cast_natCast]
  let l : {i // S i} → Point 2 := fun i => reflectPoint d (x i.val - Pi.single d t) - Pi.single d r
  let u : {i // ¬ S i} → Point 2 := fun i => x i.val - Pi.single d t - Pi.single d r
  have hil : Function.Injective l := by
    intro i j he
    have hinj : Function.Injective (reflectPoint d) :=
      (show Function.Involutive (reflectPoint d) from reflectPoint_invol d).injective
    exact Subtype.ext (hx (sub_left_injective (hinj (sub_left_injective he))))
  have hiu : Function.Injective u := by
    intro i j he
    exact Subtype.ext (hx (sub_left_injective (sub_left_injective he)))
  have hpl (i) : 0 < l i d := by
    simp only [l, reflectPoint, Pi.sub_apply, Pi.single_eq_same, Function.update_self]
    linarith only [hl _ i.property]
  have hpu (i) : 0 < u i d := by
    simp only [u, Pi.sub_apply, Pi.single_eq_same]
    linarith only [hu _ i.property]
  have ht := tendsto_packet_difference (ν := ν)
    (u := fun n => leftSites S d (q n) (k n) (z n))
    (v := fun n => rightSites S d (q n) (k n) (z n)) hμ hK hil hiu hpl hpu
    (fun i => tendsto_site_sub (tendsto_reflectSite (tendsto_site_sub (hz i.val) hq) d) hkd)
    (fun i => tendsto_site_sub (tendsto_site_sub (hz i.val) hq) hkd) hr hk hm
  refine ht.congr' (hpos.mono fun n he => ?_)
  dsimp only
  rw [← density_cut, ← density_cut, he, add_sub_cancel_left, sub_self, mul_zero]
  rw [show cutShift S d 0 (z n) = z n from funext fun i => by simp [cutShift]]

end UniqueCFT.Sampling
end
