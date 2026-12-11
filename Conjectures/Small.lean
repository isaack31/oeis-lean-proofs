import Conjectures.Certificates

/-! Small witnesses with all eight symmetries excluded. Each pair is
checked directly, independently of the method used to find it. -/
namespace Polyomino.Small

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def p20 : Cells := [
  (5,2), (7,1), (7,3), (7,2), (6,2), (6,1), (6,0),
  (5,0), (5,1), (4,1), (4,2), (4,3), (3,4), (3,3),
  (2,3), (2,2), (1,2), (1,3), (0,4), (0,3)]

def q20 : Cells := [
  (5,2), (7,0), (7,1), (7,2), (5,3), (6,3), (6,2),
  (6,1), (5,1), (4,0), (4,1), (4,2), (3,2), (3,3),
  (2,3), (2,4), (1,4), (1,3), (0,3), (0,2)]

theorem pair20 : StrongPair 20 :=
  strong_of_checks (s := p20) (t := q20)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (5, 2) (by decide) (by decide +kernel))

def p21 : Cells := [
  (5,0), (4,0), (3,0), (2,0), (0,2), (5,2), (4,2),
  (3,2), (2,2), (6,4), (5,4), (4,4), (3,4), (2,5),
  (2,4), (1,4), (1,3), (1,2), (1,1), (1,0), (0,0)]

def q21 : Cells := [
  (5,1), (4,0), (0,3), (1,3), (2,3), (3,3), (1,5),
  (2,5), (3,5), (4,5), (6,5), (5,5), (5,4), (5,3),
  (4,3), (4,2), (4,1), (3,1), (2,1), (1,1), (0,1)]

theorem pair21 : StrongPair 21 :=
  strong_of_checks (s := p21) (t := q21)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (5, 0) (by decide) (by decide +kernel))

def p22 : Cells := [
  (1,4), (1,3), (5,3), (9,0), (8,0), (8,1), (7,1),
  (7,2), (6,3), (6,2), (5,2), (4,1), (4,2), (4,3),
  (3,3), (2,2), (2,3), (2,4), (2,5), (1,5), (0,5),
  (0,4)]

def q22 : Cells := [
  (2,5), (5,3), (9,1), (9,0), (8,0), (8,1), (8,2),
  (7,2), (6,1), (7,3), (6,4), (6,3), (6,2), (5,2),
  (4,2), (4,3), (3,3), (2,3), (2,4), (1,4), (1,5),
  (0,5)]

theorem pair22 : StrongPair 22 :=
  strong_of_checks (s := p22) (t := q22)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (1, 4) (by decide) (by decide +kernel))

def p24 : Cells := [
  (6,0), (5,0), (4,0), (3,0), (2,0), (0,2), (6,2),
  (5,2), (4,2), (3,2), (2,2), (7,4), (6,4), (5,4),
  (4,4), (3,4), (2,5), (2,4), (1,4), (1,3), (1,2),
  (1,1), (1,0), (0,0)]

def q24 : Cells := [
  (6,1), (5,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (1,5), (2,5), (3,5), (4,5), (5,5), (7,5), (6,5),
  (6,4), (6,3), (5,3), (5,2), (5,1), (4,1), (3,1),
  (2,1), (1,1), (0,1)]

theorem pair24 : StrongPair 24 :=
  strong_of_checks (s := p24) (t := q24)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (6, 0) (by decide) (by decide +kernel))

def p25 : Cells := [
  (3,0), (2,0), (0,2), (3,2), (2,2), (0,4), (3,4),
  (2,4), (0,6), (3,6), (2,6), (4,8), (3,8), (2,9),
  (2,8), (1,8), (1,7), (1,6), (1,5), (1,4), (1,3),
  (1,2), (1,1), (1,0), (0,0)]

def q25 : Cells := [
  (3,1), (2,0), (0,3), (1,3), (3,3), (0,5), (1,5),
  (3,5), (0,7), (1,7), (1,9), (2,9), (4,9), (3,9),
  (3,8), (3,7), (2,7), (2,6), (2,5), (2,4), (2,3),
  (2,2), (2,1), (1,1), (0,1)]

theorem pair25 : StrongPair 25 :=
  strong_of_checks (s := p25) (t := q25)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (3, 0) (by decide) (by decide +kernel))

def p26 : Cells := [
  (3,5), (3,4), (4,5), (4,4), (4,3), (8,2), (8,1),
  (10,0), (9,1), (9,0), (8,0), (7,0), (7,1), (6,1),
  (6,2), (5,3), (5,2), (4,2), (3,2), (3,3), (2,3),
  (2,4), (2,5), (1,5), (0,5), (0,4)]

def q26 : Cells := [
  (3,5), (5,4), (8,3), (8,2), (8,1), (10,0), (10,1),
  (9,2), (9,1), (9,0), (8,0), (7,0), (7,1), (7,2),
  (6,2), (6,3), (5,3), (4,2), (4,3), (4,5), (4,4),
  (3,4), (2,4), (2,5), (1,5), (0,5)]

theorem pair26 : StrongPair 26 :=
  strong_of_checks (s := p26) (t := q26)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (3, 5) (by decide) (by decide +kernel))

def p27 : Cells := [
  (7,0), (6,0), (5,0), (4,0), (3,0), (2,0), (0,2),
  (7,2), (6,2), (5,2), (4,2), (3,2), (2,2), (8,4),
  (7,4), (6,4), (5,4), (4,4), (3,4), (2,5), (2,4),
  (1,4), (1,3), (1,2), (1,1), (1,0), (0,0)]

def q27 : Cells := [
  (7,1), (6,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (5,3), (1,5), (2,5), (3,5), (4,5), (5,5), (6,5),
  (8,5), (7,5), (7,4), (7,3), (6,3), (6,2), (6,1),
  (5,1), (4,1), (3,1), (2,1), (1,1), (0,1)]

theorem pair27 : StrongPair 27 :=
  strong_of_checks (s := p27) (t := q27)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (7, 0) (by decide) (by decide +kernel))

def p28 : Cells := [
  (5,0), (4,0), (3,0), (2,0), (0,2), (5,2), (4,2),
  (3,2), (2,2), (0,4), (5,4), (4,4), (3,4), (2,4),
  (6,6), (5,6), (4,6), (3,6), (2,7), (2,6), (1,6),
  (1,5), (1,4), (1,3), (1,2), (1,1), (1,0), (0,0)]

def q28 : Cells := [
  (5,1), (4,0), (0,3), (1,3), (2,3), (3,3), (5,3),
  (0,5), (1,5), (2,5), (3,5), (1,7), (2,7), (3,7),
  (4,7), (6,7), (5,7), (5,6), (5,5), (4,5), (4,4),
  (4,3), (4,2), (4,1), (3,1), (2,1), (1,1), (0,1)]

theorem pair28 : StrongPair 28 :=
  strong_of_checks (s := p28) (t := q28)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (5, 0) (by decide) (by decide +kernel))

def p30 : Cells := [
  (8,0), (7,0), (6,0), (5,0), (4,0), (3,0), (2,0),
  (0,2), (8,2), (7,2), (6,2), (5,2), (4,2), (3,2),
  (2,2), (9,4), (8,4), (7,4), (6,4), (5,4), (4,4),
  (3,4), (2,5), (2,4), (1,4), (1,3), (1,2), (1,1),
  (1,0), (0,0)]

def q30 : Cells := [
  (8,1), (7,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (5,3), (6,3), (1,5), (2,5), (3,5), (4,5), (5,5),
  (6,5), (7,5), (9,5), (8,5), (8,4), (8,3), (7,3),
  (7,2), (7,1), (6,1), (5,1), (4,1), (3,1), (2,1),
  (1,1), (0,1)]

theorem pair30 : StrongPair 30 :=
  strong_of_checks (s := p30) (t := q30)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (8, 0) (by decide) (by decide +kernel))

def p32 : Cells := [
  (6,0), (5,0), (4,0), (3,0), (2,0), (0,2), (6,2),
  (5,2), (4,2), (3,2), (2,2), (0,4), (6,4), (5,4),
  (4,4), (3,4), (2,4), (7,6), (6,6), (5,6), (4,6),
  (3,6), (2,7), (2,6), (1,6), (1,5), (1,4), (1,3),
  (1,2), (1,1), (1,0), (0,0)]

def q32 : Cells := [
  (6,1), (5,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (6,3), (0,5), (1,5), (2,5), (3,5), (4,5), (1,7),
  (2,7), (3,7), (4,7), (5,7), (7,7), (6,7), (6,6),
  (6,5), (5,5), (5,4), (5,3), (5,2), (5,1), (4,1),
  (3,1), (2,1), (1,1), (0,1)]

theorem pair32 : StrongPair 32 :=
  strong_of_checks (s := p32) (t := q32)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (6, 0) (by decide) (by decide +kernel))

def p33 : Cells := [
  (9,0), (8,0), (7,0), (6,0), (5,0), (4,0), (3,0),
  (2,0), (0,2), (9,2), (8,2), (7,2), (6,2), (5,2),
  (4,2), (3,2), (2,2), (10,4), (9,4), (8,4), (7,4),
  (6,4), (5,4), (4,4), (3,4), (2,5), (2,4), (1,4),
  (1,3), (1,2), (1,1), (1,0), (0,0)]

def q33 : Cells := [
  (9,1), (8,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (5,3), (6,3), (7,3), (1,5), (2,5), (3,5), (4,5),
  (5,5), (6,5), (7,5), (8,5), (10,5), (9,5), (9,4),
  (9,3), (8,3), (8,2), (8,1), (7,1), (6,1), (5,1),
  (4,1), (3,1), (2,1), (1,1), (0,1)]

theorem pair33 : StrongPair 33 :=
  strong_of_checks (s := p33) (t := q33)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (9, 0) (by decide) (by decide +kernel))

def p34 : Cells := [
  (4,6), (6,7), (4,9), (6,9), (2,9), (2,10), (3,10),
  (4,10), (5,10), (5,9), (5,8), (5,7), (5,6), (5,5),
  (5,4), (8,3), (8,1), (7,0), (7,1), (7,2), (7,3),
  (7,4), (6,4), (6,3), (5,3), (4,3), (4,4), (3,4),
  (3,5), (3,6), (3,7), (2,7), (1,7), (0,7)]

def q34 : Cells := [
  (4,4), (5,4), (5,3), (5,2), (8,1), (7,0), (7,1),
  (6,1), (5,0), (5,1), (4,1), (4,2), (4,3), (3,3),
  (0,7), (1,7), (2,7), (6,7), (5,6), (5,7), (4,7),
  (3,10), (2,10), (2,9), (2,8), (3,8), (3,7), (3,6),
  (3,5), (3,4), (2,4), (1,4), (1,5), (0,5)]

theorem pair34 : StrongPair 34 :=
  strong_of_checks (s := p34) (t := q34)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (4, 6) (by decide) (by decide +kernel))

def p35 : Cells := [
  (5,0), (4,0), (3,0), (2,0), (0,2), (5,2), (4,2),
  (3,2), (2,2), (0,4), (5,4), (4,4), (3,4), (2,4),
  (0,6), (5,6), (4,6), (3,6), (2,6), (6,8), (5,8),
  (4,8), (3,8), (2,9), (2,8), (1,8), (1,7), (1,6),
  (1,5), (1,4), (1,3), (1,2), (1,1), (1,0), (0,0)]

def q35 : Cells := [
  (5,1), (4,0), (0,3), (1,3), (2,3), (3,3), (5,3),
  (0,5), (1,5), (2,5), (3,5), (5,5), (0,7), (1,7),
  (2,7), (3,7), (1,9), (2,9), (3,9), (4,9), (6,9),
  (5,9), (5,8), (5,7), (4,7), (4,6), (4,5), (4,4),
  (4,3), (4,2), (4,1), (3,1), (2,1), (1,1), (0,1)]

theorem pair35 : StrongPair 35 :=
  strong_of_checks (s := p35) (t := q35)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (5, 0) (by decide) (by decide +kernel))

def p36 : Cells := [
  (10,0), (9,0), (8,0), (7,0), (6,0), (5,0), (4,0),
  (3,0), (2,0), (0,2), (10,2), (9,2), (8,2), (7,2),
  (6,2), (5,2), (4,2), (3,2), (2,2), (11,4), (10,4),
  (9,4), (8,4), (7,4), (6,4), (5,4), (4,4), (3,4),
  (2,5), (2,4), (1,4), (1,3), (1,2), (1,1), (1,0),
  (0,0)]

def q36 : Cells := [
  (10,1), (9,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (5,3), (6,3), (7,3), (8,3), (1,5), (2,5), (3,5),
  (4,5), (5,5), (6,5), (7,5), (8,5), (9,5), (11,5),
  (10,5), (10,4), (10,3), (9,3), (9,2), (9,1), (8,1),
  (7,1), (6,1), (5,1), (4,1), (3,1), (2,1), (1,1),
  (0,1)]

theorem pair36 : StrongPair 36 :=
  strong_of_checks (s := p36) (t := q36)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (10, 0) (by decide) (by decide +kernel))

def p37 : Cells := [
  (2,1), (2,2), (1,2), (1,3), (3,4), (3,5), (6,5),
  (6,6), (5,6), (8,3), (8,2), (8,1), (6,0), (9,3),
  (9,2), (9,1), (9,0), (8,0), (7,0), (7,1), (7,2),
  (7,3), (6,3), (5,3), (4,2), (4,3), (4,4), (4,5),
  (4,6), (3,6), (2,6), (2,5), (2,4), (1,4), (0,5),
  (0,4), (0,3)]

def q37 : Cells := [
  (1,4), (1,5), (4,5), (4,6), (3,6), (7,3), (9,1),
  (9,2), (9,3), (9,4), (8,5), (8,4), (8,3), (8,2),
  (7,2), (7,1), (4,1), (4,0), (5,0), (7,0), (6,0),
  (6,1), (6,2), (6,3), (5,3), (4,3), (3,3), (3,2),
  (2,2), (2,3), (2,4), (2,5), (2,6), (1,6), (0,6),
  (0,5), (0,4)]

theorem pair37 : StrongPair 37 :=
  strong_of_checks (s := p37) (t := q37)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (2, 1) (by decide) (by decide +kernel))

def p38 : Cells := [
  (3,8), (4,10), (3,10), (3,11), (1,11), (1,12), (2,12),
  (3,12), (4,12), (4,11), (5,11), (5,10), (5,9), (5,8),
  (4,8), (4,7), (4,5), (7,4), (8,3), (8,1), (7,0),
  (7,1), (7,2), (7,3), (6,3), (6,4), (5,4), (4,3),
  (4,4), (3,4), (3,5), (3,6), (3,7), (2,7), (2,8),
  (1,8), (0,8), (0,7)]

def q38 : Cells := [
  (4,5), (5,4), (5,2), (8,1), (7,0), (7,1), (6,1),
  (5,0), (5,1), (4,1), (4,2), (4,3), (4,4), (3,4),
  (3,5), (2,5), (1,4), (1,5), (1,6), (2,8), (2,9),
  (5,9), (5,8), (4,8), (3,8), (3,9), (3,10), (2,10),
  (2,12), (1,12), (1,11), (1,10), (1,9), (1,8), (0,8),
  (0,7), (0,6), (0,5)]

theorem pair38 : StrongPair 38 :=
  strong_of_checks (s := p38) (t := q38)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (3, 8) (by decide) (by decide +kernel))

def p39 : Cells := [
  (11,0), (10,0), (9,0), (8,0), (7,0), (6,0), (5,0),
  (4,0), (3,0), (2,0), (0,2), (11,2), (10,2), (9,2),
  (8,2), (7,2), (6,2), (5,2), (4,2), (3,2), (2,2),
  (12,4), (11,4), (10,4), (9,4), (8,4), (7,4), (6,4),
  (5,4), (4,4), (3,4), (2,5), (2,4), (1,4), (1,3),
  (1,2), (1,1), (1,0), (0,0)]

def q39 : Cells := [
  (11,1), (10,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (5,3), (6,3), (7,3), (8,3), (9,3), (1,5), (2,5),
  (3,5), (4,5), (5,5), (6,5), (7,5), (8,5), (9,5),
  (10,5), (12,5), (11,5), (11,4), (11,3), (10,3), (10,2),
  (10,1), (9,1), (8,1), (7,1), (6,1), (5,1), (4,1),
  (3,1), (2,1), (1,1), (0,1)]

theorem pair39 : StrongPair 39 :=
  strong_of_checks (s := p39) (t := q39)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (11, 0) (by decide) (by decide +kernel))

def p40 : Cells := [
  (8,0), (7,0), (6,0), (5,0), (4,0), (3,0), (2,0),
  (0,2), (8,2), (7,2), (6,2), (5,2), (4,2), (3,2),
  (2,2), (0,4), (8,4), (7,4), (6,4), (5,4), (4,4),
  (3,4), (2,4), (9,6), (8,6), (7,6), (6,6), (5,6),
  (4,6), (3,6), (2,7), (2,6), (1,6), (1,5), (1,4),
  (1,3), (1,2), (1,1), (1,0), (0,0)]

def q40 : Cells := [
  (8,1), (7,0), (0,3), (1,3), (2,3), (3,3), (4,3),
  (5,3), (6,3), (8,3), (0,5), (1,5), (2,5), (3,5),
  (4,5), (5,5), (6,5), (1,7), (2,7), (3,7), (4,7),
  (5,7), (6,7), (7,7), (9,7), (8,7), (8,6), (8,5),
  (7,5), (7,4), (7,3), (7,2), (7,1), (6,1), (5,1),
  (4,1), (3,1), (2,1), (1,1), (0,1)]

theorem pair40 : StrongPair 40 :=
  strong_of_checks (s := p40) (t := q40)
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩
    (by decide +kernel) (rejects_sound (8, 0) (by decide) (by decide +kernel))

end Polyomino.Small
