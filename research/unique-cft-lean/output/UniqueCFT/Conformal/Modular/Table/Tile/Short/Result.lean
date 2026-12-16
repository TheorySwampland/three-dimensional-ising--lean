module

public import UniqueCFT.Conformal.Modular.Table.Tile.Short.Narrow
public import UniqueCFT.Conformal.Modular.Table.Tile.Payment
public import UniqueCFT.Entropy.Pulse.Short.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a fixed pulse size the modified and original measurements
satisfy exactly the same rate estimate. The speed margin is the
instantaneous one and the total short length uses only the bend at the
two changes of direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord PulseWord.Algebra Filter
open UniqueCFT.Modular.Table UniqueCFT.Modular.Table.Tile

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R h τ k z : ℝ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ}

private theorem layout_packet {s : Speed R h τ k} {m : ℕ} {t : Finset ℕ} {f : Profile}
    (p : Layout s f m t) :
    Packet s (long m) (min (τ*h) (h/12)) (packet R h τ k f t) p.pair.val := by
  have h₀ := s.step
  refine ⟨long_straight m,lt_min (mul_pos s.shoulder h₀) (by positivity),
    min_le_left _ _,fun x hx => p.zero x ?_,p.slope,p.small,fun _ => rfl,fun _ => rfl⟩
  have hm : (1:ℝ) ≤ m := by exact_mod_cast p.positive
  have hb := mul_le_mul_of_nonneg_right hm h₀.le
  rcases min_le_iff.mp (hx.trans (min_le_right _ _)) with hl | hl
  · exact Or.inl (by linarith only [hl,hb])
  · exact Or.inr (by linarith only [hl,hb])

namespace Budget

theorem modified (b : Budget r v G) (l : Line r v z) (s : Speed R h τ k)
    {n : ℕ} (he : fraction n = 1-R*|k|) (hk : 0 < k) (hc : 1-R*mean τ k ≤ 2*fraction n)
    (B : ℝ) (f : Profile) :
    Modified r v s B f (-z + error R G n) := by
  apply Modified.of_rate
  intro η hη
  have hh := s.step
  have ht : Tendsto (fun M => duration h (long (repetitions B h M))) atTop atTop := by
    simp only [long_duration,repetitions]
    exact (count_tendsto hh (spacing_pos B h)).const_mul_atTop (by norm_num)
  have hm : 0 < min (τ*h) (h/12) := lt_min (mul_pos s.shoulder hh) (by positivity)
  apply Eventually.frequently
  filter_upwards [ht.eventually (b.recover l s.radius n hm hη)] with M hu
  intro p
  let j := (r.scale v s).reference (duration_nonneg hh.le (long (repetitions B h M)))
  have h := layout_packet p
  obtain ⟨u,d,hw,hd⟩ := hu p.pair j (h.tracks he) (slim_long h he hk hc) rfl rfl
  refine ⟨u,d,hw,?_⟩
  simpa only [length,long_duration,mul_assoc] using hd

theorem guard (b : Budget r v G) (l : Line r v z) (s : Speed R h τ k)
    {n : ℕ} (he : fraction n = 1-R*|k|) (hk : 0 < k) (hc : 1-R*mean τ k ≤ 2*fraction n) :
    limsup (Path.capRate (r.scale v s).signed h) atTop ≤ -z + error R G n := by
  let q := r.scale v s
  obtain ⟨K,hK⟩ := b.linear s he
  have hneg : Path.LinearCap (fun w => -q.signed w) K :=
    ⟨hK.nonneg,fun w hw => by rw [abs_neg]; exact hK.bound w hw⟩
  obtain ⟨a,ha⟩ := hneg.rate_bounded s.step
  have hlow : ∀ᶠ m in atTop, -a ≤ Path.capRate q.signed h m := by
    change ∀ᶠ m in atTop, Path.capRate (fun w => -q.signed w) h m ≤ a at ha
    filter_upwards [ha] with m hu
    rw [Path.capRate,neg_div] at hu
    exact neg_le.mp hu
  apply le_of_forall_pos_le_add
  intro η hη
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlow)
  have hh := s.step
  have ht : Tendsto (fun m => duration h (long m)) atTop atTop := by
    simp only [long_duration]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hh).const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (b.recover l s.radius n (mul_pos s.shoulder hh) hη)] with m hu
  let j := q.reference (duration_nonneg hh.le (long m))
  have p := Packet.empty s (long_straight m)
  obtain ⟨u,d,⟨w,hj,hi,h₁,h₂⟩,hd⟩ := hu (s.guardedPair (long_straight m)) j
    (p.tracks he) (slim_long p he hk hc) rfl rfl
  have hs : q.signed (long m) ≤ u-d := by
    rw [q.signed_eq (long_straight m) rfl (i := s.guardedPair (long_straight m)) rfl rfl,
      RailFamily.signed_eq _ v hj hi]
    exact sub_le_sub h₁ h₂
  rw [Path.capRate,← long_eq]
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 4*(m : ℝ)*h)).trans ?_
  simpa only [long_duration,mul_assoc] using hd

end Budget
end UniqueCFT.Entropy.Pulse.Short
end
