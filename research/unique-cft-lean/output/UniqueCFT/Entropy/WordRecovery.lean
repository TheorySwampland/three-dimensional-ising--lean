module

public import UniqueCFT.Entropy.WordConditional

/-!
# The two inclusion chain rules from matrix recovery

The joint factors tend to the full testing algebra on the product directed
set. At a fixed second factor the finite chain gives an iterated limit,
using inner recovery on a single finite test. The product limit must
agree with this iterated limit, including when either is infinite.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology
open scoped ENNReal

private theorem double_limit {f : ℕ × ℕ → ℝ≥0∞} {g : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 a)) (hg : ∀ m, Tendsto (fun n => f (n, m)) atTop (𝓝 (g m)))
    (hb : Tendsto g atTop (𝓝 b)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨z, haz, hzb⟩ := exists_between h
    obtain ⟨p, hp⟩ := eventually_atTop.1 (hf.eventually_lt_const haz)
    refine False.elim (hzb.not_ge (le_of_tendsto hb ?_))
    filter_upwards [eventually_ge_atTop p.2] with m hm
    apply le_of_tendsto (hg m)
    filter_upwards [eventually_ge_atTop p.1] with n hn
    exact (hp (n, m) ⟨hn, hm⟩).le
  · exact h
  · obtain ⟨z, hbz, hza⟩ := exists_between h
    obtain ⟨p, hp⟩ := eventually_atTop.1 (hf.eventually_const_lt hza)
    refine False.elim (hbz.not_ge (ge_of_tendsto hb ?_))
    filter_upwards [eventually_ge_atTop p.2] with m hm
    apply ge_of_tendsto (hg m)
    filter_upwards [eventually_ge_atTop p.1] with n hn
    exact (hp (n, m) ⟨hn, hm⟩).le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q X Y : VonNeumannAlgebra H} {Ω : H}

/-- Recovery inputs for finite matrix tests. Only one and two natural
indices are used. -/
structure Recovery (Ω : H) : Prop where
  single : ∀ {S : ℕ → VonNeumannAlgebra H} {X}, Matrices atTop S X → Transfers Ω atTop S X
  pair : ∀ {S T : ℕ → VonNeumannAlgebra H} {X Y}, Matrices atTop S X → Matrices atTop T Y →
    Apart X Y →
      Matrices atTop (fun p : ℕ × ℕ => join (S p.1) (T p.2)) (join X Y) ∧
      Transfers Ω atTop (fun p : ℕ × ℕ => join (S p.1) (T p.2)) (join X Y)

theorem Recovery.split (hr : Recovery Ω) (hΩ : ‖Ω‖ = 1) (hf : FiniteChain Ω)
    (had : Adjoins Ω) (hpq : P ≤ Q) (hqx : Apart Q X) (hqy : Apart Q Y)
    (hxy : Apart X Y) (hx : Approximable X) (hy : Approximable Y) :
    chargeAt Ω P Q (join X Y) =
      chargeAt Ω P Q X + chargeAt Ω (join P X) (join Q X) Y := by
  obtain ⟨S, hs⟩ := hx
  obtain ⟨T, ht⟩ := hy
  obtain ⟨hm, htr⟩ := hr.pair hs ht hxy
  have hp := Transfers.tendsto htr hm hpq (hqx.join_right hqy)
  have hx := Transfers.tendsto (hr.single hs) hs hpq hqx
  have hy := Transfers.tendsto (hr.single ht) ht (join_mono hpq le_rfl) (hqy.join_left hxy)
  refine double_limit hp ?_ (tendsto_const_nhds.add hy)
  intro m
  have hty := (hqy.join_left hxy).symm.mono (ht.subset m) le_rfl
  have h₁ := (had hs hqx).mutual_tendsto hΩ (ht.factor m) hty
  have h₂ := (had hs (hqx.mono hpq le_rfl)).mutual_tendsto hΩ (ht.factor m)
    (hty.mono le_rfl (join_mono hpq le_rfl))
  refine (hx.add (ENNReal.tendsto_ofReal (h₁.sub h₂))).congr' ?_
  exact Eventually.of_forall fun n =>
    (FiniteChain.split hf hΩ (hs.factor n) (ht.factor m)
      (hxy.mono (hs.subset n) (ht.subset m)) hpq
      (hqx.mono le_rfl (hs.subset n)) (hqy.mono le_rfl (ht.subset m))).symm

theorem Recovery.chain (hr : Recovery Ω) (hΩ : ‖Ω‖ = 1)
    (hf : FiniteChain Ω) (had : Adjoins Ω) : (vacuumGain Ω).Chain where
  inclusion hpq hqt ht hx := by
    obtain ⟨S, hs⟩ := hx
    exact Transfers.inclusion (hr.single hs) hs hΩ hpq hqt ht
  split hpq hqx hqy hxy hx hy := hr.split hΩ hf had hpq hqx hqy hxy hx hy

end UniqueCFT.Entropy.PulseWord.Algebra
end
