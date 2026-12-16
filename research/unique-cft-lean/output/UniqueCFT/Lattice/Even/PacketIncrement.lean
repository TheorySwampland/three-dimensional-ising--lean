module

public import UniqueCFT.Lattice.Even.PacketLimit

/-! A relative change of the separation by a vanishing amount produces
a vanishing change in the normalized mixed moment of two packets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem eventually_positive (hm : IsVanishingMesh mesh)
    {u : ℕ → ι → Site} {x : ι → Point 2} {d : Fin 3} (hp : ∀ i, 0 < x i d)
    (hu : ∀ i, Tendsto (fun n => latticePoint (mesh n) (u n i)) atTop (𝓝 (x i))) :
    ∀ᶠ n in atTop, ∀ i, 0 < u n i d := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(tendsto_pi_nhds.mp (hu i) d).eventually_const_lt (hp i)] with n hn
  have h : 0 < (u n i d : ℝ) := pos_of_mul_pos_right hn (hm.1 n).le
  exact_mod_cast h

/-- Each shifted pair has the same normalized limit up to an error
tending to zero. No limit is assumed for either moment individually. -/
theorem tendsto_packet_difference (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {d : Fin 3}
    {u : ℕ → ι → Site} {v : ℕ → κ → Site} {x : ι → Point 2} {y : κ → Point 2}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxp : ∀ i, 0 < x i d) (hyp : ∀ j, 0 < y j d)
    (hu : ∀ i, Tendsto (fun n => latticePoint (mesh n) (u n i)) atTop (𝓝 (x i)))
    (hv : ∀ j, Tendsto (fun n => latticePoint (mesh n) (v n j)) atTop (𝓝 (y j)))
    {i j : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hi : Tendsto (fun n => mesh n * i n) atTop (𝓝 r))
    (hj : Tendsto (fun n => mesh n * j n) atTop (𝓝 r)) :
    Tendsto (fun n =>
      indexedDensity ν p (mesh n) (packetPair d (u n) (v n) (i n) (i n)) -
      indexedDensity ν p (mesh n) (packetPair d (u n) (v n) (j n) (j n)))
      atTop (𝓝 0) := by
  obtain ⟨A, _, hA⟩ := reflectedDensity_bound (ν := ν) hμ hK hx hxp hu
  obtain ⟨B, _, hB⟩ := reflectedDensity_bound (ν := ν) hμ hK hy hyp hv
  have hmin := hi.min hj
  rw [min_self] at hmin
  have hlim := (((hi.sub hj).abs.mul_const (2 * (A+B))).div hmin hr.ne')
  simp only [sub_self, abs_zero, zero_mul, zero_div] at hlim
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim)
  filter_upwards [hA, hB, hmin.eventually_const_lt hr, eventually_positive hμ.1 hxp hu,
    eventually_positive hμ.1 hyp hv] with n ha hb hk hp hq
  have h := even_pair_increment (packet_bounded ν p (mesh n) (u n) hp)
    (packet_bounded ν p (mesh n) (v n) hq)
    (packet_evenPair ν p (mesh n) hp hp) (packet_evenPair ν p (mesh n) hq hq)
    (packet_evenPair ν p (mesh n) hp hq) (min_le_left (i n) (j n)) (min_le_right _ _)
  simp only [pairing_eq] at h
  have hb' := add_le_add ((le_abs_self _).trans ha) ((le_abs_self _).trans hb)
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg _))
  have hscaled := mul_le_mul_of_nonneg_left h' (hμ.1.1 n).le
  rw [← mul_assoc, Nat.cast_min, mul_min_of_nonneg _ _ (hμ.1.1 n).le] at hscaled
  rw [← mul_assoc (mesh n) |(i n : ℝ) - j n|,
    show mesh n * |(i n : ℝ) - j n| = |mesh n * i n - mesh n * j n| by
      rw [← mul_sub, abs_mul, abs_of_pos (hμ.1.1 n)]] at hscaled
  exact (le_div_iff₀' hk).mpr hscaled

end UniqueCFT.Sampling
end
