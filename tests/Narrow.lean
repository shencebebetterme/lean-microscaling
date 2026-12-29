import Microscaling.Narrow.Sign

open MX.Narrow
set_option exponentiation.threshold 512

/- All values use 2⁻²⁹⁸ ticks. The sign is explicit so a cast preserves
a negative underflow, including −0 at the binary32 input. -/
example : half.passes true 0 0x8000 = true := by decide +kernel
example : half.passes true 0 0 = false := by decide +kernel
example : half.passes false (2^273) 0 = true := by decide +kernel
example : half.passes false (2^273+1) 1 = true := by decide +kernel
example : half.passes true (2047*2^273) 0x8400 = true := by decide +kernel
example : half.passes true (2047*2^273-1) 0x83ff = true := by decide +kernel
example : half.passes false (65520*2^298-1) 0x7bff = true := by decide +kernel
example : half.passes false (65520*2^298) 0x7bff = false := by decide +kernel
example : half.passes false (65520*2^298) 0x7c00 = false := by decide +kernel
example : half.passes false 0 0x10000 = false := by decide +kernel
example : single.passes true (2^148) 0x80000000 = true := by decide +kernel
example : single.passes true (2^148+1) 0x80000001 = true := by decide +kernel
example : single.passes false (2^426) 0x7f7fffff = false := by decide +kernel
example : single.passes false 0 (2^32) = false := by decide +kernel
example : (Record.mk [] 0 0 0).verdict = .block := by decide +kernel

/- Endpoints of the entire constructive family, with the direction of
the error determined by parity. -/
example : ∃ r : Record, r.output = 0 ∧ r.comparison = 1 ∧ r.DoubleError := by
  obtain ⟨r, _, _, _, out, ref, bad⟩ :=
    Construct.every_boundary (i := 0) (by decide)
  exact ⟨r, out, ref, Record.double_error bad⟩

example : ∃ r : Record, r.output = 0x7bfe ∧ r.comparison = 0x7bff ∧ r.DoubleError := by
  obtain ⟨r, _, _, _, out, ref, bad⟩ :=
    Construct.every_boundary (i := 0x7bfe) (by decide)
  exact ⟨r, out, ref, Record.double_error bad⟩

example : ∃ r : Record, r.output = 0x8000 ∧ r.comparison = 0x8001 ∧ r.DoubleError := by
  obtain ⟨r, _, _, _, out, ref, bad⟩ :=
    Construct.every_signed_boundary (i := 0) (by decide) true
  exact ⟨r, out, ref, bad⟩
