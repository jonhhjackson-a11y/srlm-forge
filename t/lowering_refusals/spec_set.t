t 1
task tf(p: set) returns (q: set)
  ensures q == sf(p)
spec fun sf(a: set): set = a
{
  q := p;
}
