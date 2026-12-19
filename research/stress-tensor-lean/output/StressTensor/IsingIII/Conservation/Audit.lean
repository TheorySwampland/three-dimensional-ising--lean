module

import StressTensor.IsingIII.Conservation.Main

namespace StressTensor.IsingIII.Conservation

#check @Site
#print axioms Site
#check @Cfg
#print axioms Cfg
#check @Op
#print axioms Op
#check @Supported
#print axioms Supported
#check @arc
#print axioms arc
#check @box
#print axioms box
#check @LocalSum
#print axioms LocalSum
#check @spin
#print axioms spin
#check @energy
#print axioms energy
#check @field
#print axioms field
#check @D
#print axioms D
#check @B
#print axioms B
#check @U
#print axioms U
#check @Rigidity
#print axioms Rigidity
#print Rigidity

#check @flip
#print axioms flip
#check @flip_self
#print axioms flip_self
#check @flip_other
#print axioms flip_other
#check @flip_flip
#print axioms flip_flip
#check @flip_comm
#print axioms flip_comm
#check @DiagAt
#print axioms DiagAt
#check @Quiet
#print axioms Quiet
#check @X
#print axioms X
#check @Z
#print axioms Z
#check @br
#print axioms br
#check @rotate
#print axioms rotate
#check @tilt
#print axioms tilt
#check @ratio
#print axioms ratio

#check @spin_not
#print axioms spin_not
#check @spin_ne_zero
#print axioms spin_ne_zero
#check @spin_injective
#print axioms spin_injective
#check @ratio_ne
#print axioms ratio_ne
#check @link
#print axioms link
#check @link_ne
#print axioms link_ne
#check @link_eq_one_iff
#print axioms link_eq_one_iff
#check @link_flip
#print axioms link_flip
#check @nearSum
#print axioms nearSum
#check @energy_flip
#print axioms energy_flip
#check @ratio_horizontal
#print axioms ratio_horizontal
#check @ratio_vertical
#print axioms ratio_vertical

#check @Site
#print axioms Site
#check @Cfg
#print axioms Cfg
#check @Op
#print axioms Op
#check @Supported.quiet
#print axioms Supported.quiet
#check @quiet_zero
#print axioms quiet_zero
#check @Quiet.sum
#print axioms Quiet.sum
#check @Quiet.sub
#print axioms Quiet.sub
#check @Quiet.smul
#print axioms Quiet.smul
#check @X_mul
#print axioms X_mul
#check @mul_X
#print axioms mul_X
#check @br_X
#print axioms br_X
#check @br_Z
#print axioms br_Z
#check @spin_sub_ne
#print axioms spin_sub_ne
#check @br_Z_eq_zero
#print axioms br_Z_eq_zero
#check @br_X_eq_zero
#print axioms br_X_eq_zero
#check @quiet_iff
#print axioms quiet_iff
#check @Quiet.brZ
#print axioms Quiet.brZ
#check @Quiet.brX
#print axioms Quiet.brX
#check @br_zero
#print axioms br_zero
#check @br_mul
#print axioms br_mul
#check @Quiet.mul
#print axioms Quiet.mul
#check @Quiet.bracket
#print axioms Quiet.bracket
#check @quiet_Z
#print axioms quiet_Z
#check @quiet_X
#print axioms quiet_X
#check @br_swap
#print axioms br_swap
#check @scalar_of_quiet
#print axioms scalar_of_quiet

#check @rotate_zero
#print axioms rotate_zero
#check @rotate_eq_zero
#print axioms rotate_eq_zero
#check @quiet_tilt
#print axioms quiet_tilt
#check @br_tilt_of_diag
#print axioms br_tilt_of_diag
#check @Quiet.brTilt
#print axioms Quiet.brTilt
#check @quiet_iff_tilt
#print axioms quiet_iff_tilt
#check @rotate_neg_tilt
#print axioms rotate_neg_tilt
#check @rotate_tilt_neg
#print axioms rotate_tilt_neg
#check @quiet_rotate_iff
#print axioms quiet_rotate_iff
#check @quiet_of_two_diag
#print axioms quiet_of_two_diag
#check @Apart
#print axioms Apart
#check @Apart.symm
#print axioms Apart.symm
#check @Apart.tilt_left
#print axioms Apart.tilt_left
#check @apart_of_tilt
#print axioms apart_of_tilt
#check @Apart.rotate
#print axioms Apart.rotate
#check @Apart.of_left
#print axioms Apart.of_left
#check @br_sum
#print axioms br_sum
#check @Apart.sum
#print axioms Apart.sum
#check @Apart.zero_of_diff
#print axioms Apart.zero_of_diff
#check @Apart.flip_eq
#print axioms Apart.flip_eq
#check @Apart.mixed
#print axioms Apart.mixed

#check @BoundedBy
#print axioms BoundedBy
#check @BoundedBy.rotate
#print axioms BoundedBy.rotate
#check @LocalSum.bound
#print axioms LocalSum.bound
#check @LocalSum.column
#print axioms LocalSum.column
#check @LocalSum.row
#print axioms LocalSum.row
#check @Band
#print axioms Band
#check @Band.other
#print axioms Band.other
#check @Band.reverse
#print axioms Band.reverse
#check @Band.nonzero
#print axioms Band.nonzero
#check @band_of_intertwine
#print axioms band_of_intertwine
#check @Span
#print axioms Span
#check @Span.rev
#print axioms Span.rev
#check @Span.move
#print axioms Span.move
#check @Span.distinct
#print axioms Span.distinct
#check @Span.outside
#print axioms Span.outside

#check @NoDouble
#print axioms NoDouble
#check @NoDouble.diag
#print axioms NoDouble.diag
#check @Hit
#print axioms Hit
#check @Hit.eq_of_apart
#print axioms Hit.eq_of_apart
#check @Hit.eq_of_noDouble
#print axioms Hit.eq_of_noDouble
#check @not_near_ne
#print axioms not_near_ne
#check @Band.noDouble
#print axioms Band.noDouble
#check @Band.single
#print axioms Band.single
#check @Band.hit_column
#print axioms Band.hit_column
#check @Band.hit_outside
#print axioms Band.hit_outside
#check @Band.hit_beyond
#print axioms Band.hit_beyond

#check @probe
#print axioms probe
#check @rotate_probe
#print axioms rotate_probe
#check @probe_of_apart
#print axioms probe_of_apart
#check @apart_of_probes
#print axioms apart_of_probes
#check @quiet_probe
#print axioms quiet_probe
#check @probe_ne_iff
#print axioms probe_ne_iff
#check @probe_ne_some
#print axioms probe_ne_some
#check @diag_probe
#print axioms diag_probe
#check @Hit.eq_of_quiet
#print axioms Hit.eq_of_quiet
#check @Hit.diff_of_quiet
#print axioms Hit.diff_of_quiet

#check @four_entries
#print axioms four_entries
#check @advance
#print axioms advance
#check @advance_fst
#print axioms advance_fst
#check @advance_snd
#print axioms advance_snd
#check @Span.shift
#print axioms Span.shift
#check @Span.gap
#print axioms Span.gap
#check @Span.gap_ne
#print axioms Span.gap_ne
#check @Span.before_ne
#print axioms Span.before_ne
#check @Band.exchange
#print axioms Band.exchange
#check @Band.cross_ne
#print axioms Band.cross_ne
#check @Band.cross
#print axioms Band.cross

#check @Band.invariant
#print axioms Band.invariant
#check @FreeRow
#print axioms FreeRow
#check @FreeRow.reverse
#print axioms FreeRow.reverse
#check @FreeRow.of_far
#print axioms FreeRow.of_far
#check @FreeRow.eq_spin
#print axioms FreeRow.eq_spin
#check @Band.top_eq
#print axioms Band.top_eq
#check @Band.top_diag
#print axioms Band.top_diag
#check @Band.descend
#print axioms Band.descend
#check @Band.probe_zero
#print axioms Band.probe_zero

#check @Band.narrow
#print axioms Band.narrow
#check @Band.scalar
#print axioms Band.scalar
#check @Band.conclusion
#print axioms Band.conclusion
#check @rigidity
#print axioms rigidity
#check @finite_rigidity
#print axioms finite_rigidity
#check @commuting_scalar
#print axioms commuting_scalar
#print Rigidity
