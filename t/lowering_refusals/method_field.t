datatype Pt = Pt(x: int, y: int)
t 1
task tf(p: Pt) returns (r: int)
  ensures r == p.x
method m(a: Pt) returns (n: int)
  ensures n == a.x
{
  n := a.x;
}
{
  r := m(p);
}
